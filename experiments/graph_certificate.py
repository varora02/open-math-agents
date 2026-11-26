"""Emit a standalone Lean certificate for a small graph's adjacency characteristic polynomial.

    python3 -I experiments/graph_certificate.py --cycle 6 > /tmp/CycleSix.lean
    (cd .oma/formal-conjectures && lake env lean /tmp/CycleSix.lean)

The --graph option accepts the same {"vertices": n, "edges": [[u,v], ...]} input as
graph_spectrum.py. The cycle form additionally proves the identity for Mathlib's cycleGraph.
Integer spectra use rational diagonalization witnesses. Other spectra use a determinant
expansion, which grows quickly with the size and density of the input.
"""
import argparse
from fractions import Fraction
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import graph_spectrum


def reduced_rows(rows, width):
    """Return the reduced row-echelon form, pivoting only in the first width columns."""
    mat = [list(map(Fraction, row)) for row in rows]
    pivots = []
    for col in range(width):
        i = len(pivots)
        pivot = next((k for k in range(i, len(mat)) if mat[k][col]), None)
        if pivot is None:
            continue
        mat[i], mat[pivot] = mat[pivot], mat[i]
        divisor = mat[i][col]
        mat[i] = [a / divisor for a in mat[i]]
        for k, row in enumerate(mat):
            if k != i and row[col]:
                factor = row[col]
                mat[k] = [a - factor * b for a, b in zip(row, mat[i])]
        pivots.append(col)
    return mat, pivots


def factors(adjacency, multiplicities):
    """Construct P and Q with PQ=A and QP diagonal, using rational eigenspaces."""
    n = len(adjacency)
    basis, eigenvalues = [], []
    for root, multiplicity in multiplicities.items():
        rows = [[int(j in row) - root * (i == j) for j in range(n)]
                for i, row in enumerate(adjacency)]
        rows, pivots = reduced_rows(rows, n)
        free = [j for j in range(n) if j not in pivots]
        if len(free) != multiplicity:
            raise ValueError(f"unexpected eigenspace dimension for {root}")
        for col in free:
            vector = [Fraction(j == col) for j in range(n)]
            for i, j in enumerate(pivots):
                vector[j] = -rows[i][col]
            basis.append(vector)
            eigenvalues.append(root)
    p = [list(row) for row in zip(*basis)]
    augmented = [row + [int(i == j) for j in range(n)] for i, row in enumerate(p)]
    inverse, pivots = reduced_rows(augmented, n)
    if len(pivots) != n:
        raise ValueError("eigenvectors do not span the vertex space")
    q = [[root * value for value in row[n:]] for row, root in zip(inverse, eigenvalues)]
    return p, q, eigenvalues


def matrix_literal(rows):
    if not rows:
        return "fun i => Fin.elim0 i"
    return "!![" + ";\n    ".join(", ".join(map(str, row)) for row in rows) + "]"


def polynomial(coefficients):
    terms = []
    for index, value in enumerate(coefficients):
        if value == 0:
            continue
        degree = len(coefficients) - index - 1
        factors = []
        if abs(value) != 1 or not degree:
            factors.append(str(abs(value)))
        if degree:
            factors.append("X" if degree == 1 else f"X ^ {degree}")
        sign = (" - " if terms else "-") if value < 0 else (" + " if terms else "")
        terms.append(sign + " * ".join(factors))
    return "".join(terms) or "0"


def certificate(adjacency, is_cycle):
    n = len(adjacency)
    data = graph_spectrum.spectrum(adjacency)
    rows = [[int(j in row) for j in range(n)] for row in adjacency]
    rhs = polynomial(data["charpoly_desc"])
    text = ["import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic",
            "import Mathlib.LinearAlgebra.Matrix.Notation", "import Mathlib.Tactic.NormNum",
            "import Mathlib.Tactic.Ring"]
    if is_cycle:
        text += ["import Mathlib.Combinatorics.SimpleGraph.CycleGraph",
                 "import Mathlib.Combinatorics.SimpleGraph.AdjMatrix"]
    text += ["", "namespace GraphCertificate", "", "open Matrix Polynomial", "",
             f"abbrev M := Matrix (Fin {n}) (Fin {n}) ℚ", "",
             "def adjacency : M := " + matrix_literal(rows), ""]
    goal = f"theorem charpoly_certificate : adjacency.charpoly = ({rhs} : ℚ[X]) := by"
    if n == 0:
        text += [goal, "  simp [Matrix.charpoly]"]
    elif data["residual_factor_desc"] == [1]:
        p, q, diag = factors(adjacency, data["integer_root_multiplicities"])
        text += ["private def P : M := " + matrix_literal(p), "",
                 "private def Q : M := " + matrix_literal(q), "",
                 f"private def eigenvalues : Fin {n} → ℚ := ![" + ", ".join(map(str, diag)) + "]",
                 "", goal, "  have hA : P * Q = adjacency := by decide +kernel",
                 "  have hD : Q * P = Matrix.diagonal eigenvalues := by decide +kernel",
                 "  rw [← hA, Matrix.charpoly_mul_comm, hD, Matrix.charpoly_diagonal]",
                 "  norm_num [eigenvalues, Fin.prod_univ_succ, Polynomial.C_ofNat] <;> ring"]
    else:
        char_rows = [["X" if i == j else str(-value) for j, value in enumerate(row)]
                     for i, row in enumerate(rows)]
        text += [goal, "  have entries : adjacency.charmatrix = " + matrix_literal(char_rows) + " := by",
                 "    ext i j", "    fin_cases i <;> fin_cases j <;> norm_num [adjacency, Matrix.charmatrix_apply, Matrix.diagonal_apply]",
                 "  rw [Matrix.charpoly, entries]",
                 "  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove] <;> ring"]
    text += ["", "#print axioms charpoly_certificate"]
    if is_cycle:
        text += ["", f"theorem cycle_charpoly : ((SimpleGraph.cycleGraph {n}).adjMatrix ℚ).charpoly =",
                 f"    ({rhs} : ℚ[X]) := by",
                 f"  have h : (SimpleGraph.cycleGraph {n}).adjMatrix ℚ = adjacency := by decide +kernel",
                 "  rw [h, charpoly_certificate]", "", "#print axioms cycle_charpoly"]
    return "\n".join(text + ["", "end GraphCertificate", ""])


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--cycle", type=int, metavar="N")
    source.add_argument("--graph", type=argparse.FileType("r", encoding="utf-8"), metavar="FILE")
    args = parser.parse_args()
    try:
        is_cycle = args.cycle is not None
        adjacency = graph_spectrum.cycle(args.cycle) if is_cycle else graph_spectrum.neighbors(json.load(args.graph))
        print(certificate(adjacency, is_cycle), end="")
    except ValueError as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
