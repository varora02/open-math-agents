"""Exact spectral data for small undirected simple graphs.

    python3 -I experiments/graph_spectrum.py --cycle 6
    python3 -I experiments/graph_spectrum.py --graph graph.json
    python3 -I experiments/graph_spectrum.py --self-check
    python3 -I experiments/graph_spectrum.py --find-gap 4

Graph JSON has the form {"vertices": 3, "edges": [[0, 1]]}. Isolated
vertices count. Use --graph - for standard input. Polynomial coefficient
arrays are in descending order. The outputs are candidate data for a Lean proof.
"""
import argparse
from fractions import Fraction
from itertools import combinations, permutations
import json
import sys


def neighbors(graph):
    if not isinstance(graph, dict) or set(graph) != {"vertices", "edges"}:
        raise ValueError('expected an object with keys "vertices" and "edges"')
    n, edges = graph["vertices"], graph["edges"]
    if type(n) is not int or n < 0 or not isinstance(edges, list):
        raise ValueError("vertices must be a nonnegative integer and edges must be an array")
    adjacency = [set() for _ in range(n)]
    for edge in edges:
        if not isinstance(edge, (list, tuple)) or len(edge) != 2:
            raise ValueError(f"invalid edge: {edge!r}")
        u, v = edge
        if any(type(i) is not int or not 0 <= i < n for i in edge):
            raise ValueError(f"edge endpoints must be vertex indices in [0, {n}): {edge!r}")
        if u == v or v in adjacency[u]:
            raise ValueError(f"loop or repeated undirected edge: {edge!r}")
        adjacency[u].add(v)
        adjacency[v].add(u)
    return adjacency


def cycle(n):
    if n < 0:
        raise ValueError("cycle order must be nonnegative")
    # Match Mathlib's cycleGraph at 0, 1 and 2 as well.
    edges = [(i, i + 1) for i in range(n - 1)]
    if n > 2:
        edges.append((n - 1, 0))
    return neighbors({"vertices": n, "edges": edges})


def charpoly(adjacency):
    """Faddeev–LeVerrier recurrence, multiplying by the 0/1 adjacency matrix."""
    n = len(adjacency)
    indices = range(n)
    matrix = [[int(i == j) for j in indices] for i in indices]
    coefficients = [1]
    for k in range(1, n + 1):
        matrix = [[sum(matrix[j][col] for j in row) for col in indices] for row in adjacency]
        coefficient, remainder = divmod(-sum(matrix[i][i] for i in indices), k)
        if remainder:
            raise ArithmeticError("nonintegral characteristic coefficient")
        coefficients.append(coefficient)
        for i in indices:
            matrix[i][i] += coefficient
    return coefficients


def sign_changes(coefficients):
    signs = [value > 0 for value in coefficients if value]
    return sum(left != right for left, right in zip(signs, signs[1:]))


def root_signs(coefficients):
    n = len(coefficients) - 1
    zero = next(i for i, value in enumerate(reversed(coefficients)) if value)
    positive = sign_changes(coefficients)
    negative = sign_changes(value * (-1) ** i for i, value in enumerate(coefficients))
    # Descartes' upper bounds for p(x) and p(-x) are tight for real-rooted p.
    # A symmetric adjacency matrix has n real eigenvalues with multiplicity.
    if positive + negative + zero != n:
        raise ArithmeticError("sign variations do not account for every eigenvalue")
    return positive, negative, zero


def integer_factors(coefficients, degree_bound):
    # The absolute value of any adjacency eigenvalue is at most the maximum degree.
    factors = {}
    remaining = coefficients[:]
    for root in range(-degree_bound, degree_bound + 1):
        while len(remaining) > 1:
            divided = [remaining[0]]
            for coefficient in remaining[1:]:
                divided.append(root * divided[-1] + coefficient)
            if divided.pop():
                break
            factors[root] = factors.get(root, 0) + 1
            remaining = divided
    return factors, remaining


def spectrum(adjacency):
    coefficients = charpoly(adjacency)
    positive, negative, zero = root_signs(coefficients)
    factors, residual = integer_factors(coefficients, max(map(len, adjacency), default=0))
    return {"vertices": len(adjacency), "edges": sum(map(len, adjacency)) // 2,
            "charpoly_desc": coefficients, "integer_root_multiplicities": factors,
            "residual_factor_desc": residual, "inertia": {"positive": positive,
            "negative": negative, "zero": zero}, "cvetkovic": zero + min(positive, negative)}


def permutation_charpoly(adjacency):
    """Independent small-order oracle: expand det(xI-A) by permutations."""
    n = len(adjacency)
    coefficients = [0] * (n + 1)
    for perm in permutations(range(n)):
        moved = [i for i, j in enumerate(perm) if i != j]
        if all(perm[i] in adjacency[i] for i in moved):
            inversions = sum(a > b for a, b in combinations(perm, 2))
            coefficients[len(moved)] += (-1) ** (inversions + len(moved))
    return coefficients


def congruence_inertia(adjacency):
    """Independent sign oracle: rational symmetric 1x1 and 2x2 Schur complements."""
    matrix = [[Fraction(int(j in row)) for j in range(len(adjacency))] for row in adjacency]
    positive = negative = zero = 0
    while matrix:
        diagonal = matrix[0][0]
        tail = range(1, len(matrix))
        if diagonal:
            positive += diagonal > 0
            negative += diagonal < 0
            matrix = [[matrix[i][j] - matrix[i][0] * matrix[0][j] / diagonal
                       for j in tail] for i in tail]
            continue
        pivot = next((j for j in tail if matrix[0][j]), None)
        if pivot is None:
            zero += 1
            matrix = [row[1:] for row in matrix[1:]]
            continue
        # The leading block [[0, b], [b, d]] has determinant -b².
        positive += 1
        negative += 1
        b, d = matrix[0][pivot], matrix[pivot][pivot]
        rest = [i for i in tail if i != pivot]
        matrix = [[matrix[i][j] + d * matrix[i][0] * matrix[0][j] / (b * b)
                   - (matrix[i][0] * matrix[pivot][j] + matrix[i][pivot] * matrix[0][j]) / b
                   for j in rest] for i in rest]
    return positive, negative, zero


def self_check():
    counts = []
    for n in range(6):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            edges = [edge for bit, edge in enumerate(pairs) if mask & (1 << bit)]
            adjacency = neighbors({"vertices": n, "edges": edges})
            coefficients = charpoly(adjacency)
            if coefficients != permutation_charpoly(adjacency):
                raise ArithmeticError(f"characteristic polynomial differs: {n=}, {edges=}")
            if root_signs(coefficients) != congruence_inertia(adjacency):
                raise ArithmeticError(f"eigenvalue counts differ: {n=}, {edges=}")
        counts.append(1 << len(pairs))
    return {"graphs_by_order_from_zero": counts, "graphs_checked": sum(counts),
            "characteristic_oracle": "Leibniz expansion", "inertia_oracle": "rational congruence"}



def connected_bipartite(adjacency):
    if not adjacency:
        return False
    colors = {0: False}
    stack = [0]
    while stack:
        vertex = stack.pop()
        for neighbor in adjacency[vertex]:
            if neighbor not in colors:
                colors[neighbor] = not colors[vertex]
                stack.append(neighbor)
            elif colors[vertex] == colors[neighbor]:
                return False
    return len(colors) == len(adjacency)


def find_gap(max_order):
    """Find a smallest connected bipartite graph with α strictly below the inertia bound."""
    if max_order < 0:
        raise ValueError("maximum order must be nonnegative")
    visited, eligible = 0, 0
    for n in range(max_order + 1):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            visited += 1
            edges = [edge for bit, edge in enumerate(pairs) if mask & (1 << bit)]
            adjacency = neighbors({"vertices": n, "edges": edges})
            if not connected_bipartite(adjacency):
                continue
            eligible += 1
            independent = next(vertices for size in range(n, -1, -1)
                               for vertices in combinations(range(n), size)
                               if all(v not in adjacency[u] for u, v in combinations(vertices, 2)))
            data = spectrum(adjacency)
            if data["cvetkovic"] == len(independent):
                continue
            if data["cvetkovic"] < len(independent):
                raise ArithmeticError("computed inertia bound is smaller than an independent set")
            # A matching of k edges proves every independent set has at most n-k vertices.
            # For a bipartite graph such a matching attains n-alpha (König's theorem).
            matching = next(m for m in combinations(edges, n - len(independent))
                            if len({u for edge in m for u in edge}) == 2 * len(m))
            if (permutation_charpoly(adjacency) != data["charpoly_desc"] or
                congruence_inertia(adjacency) != root_signs(data["charpoly_desc"])):
                raise ArithmeticError("independent spectral checks disagree")
            return {"examined": visited, "connected_bipartite_examined": eligible, "witness": {
                    "vertices": n, "edges": edges, "independent_set": independent,
                    "matching_upper_bound_witness": matching, "alpha": len(independent),
                    "spectrum": data}, "all_smaller_orders_exhausted": True}
    return {"examined": visited, "connected_bipartite_examined": eligible,
            "max_order_exhausted": max_order, "witness": None}

def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--cycle", type=int, metavar="N")
    source.add_argument("--graph", type=argparse.FileType("r", encoding="utf-8"), metavar="FILE")
    source.add_argument("--self-check", action="store_true")
    source.add_argument("--find-gap", type=int, metavar="MAX_ORDER",
                        help="find a smallest connected bipartite graph with slack in the inertia bound")
    args = parser.parse_args()
    try:
        if args.self_check:
            result = self_check()
        elif args.find_gap is not None:
            result = find_gap(args.find_gap)
        elif args.cycle is not None:
            result = spectrum(cycle(args.cycle))
        else:
            result = spectrum(neighbors(json.load(args.graph)))
    except ValueError as error:
        parser.error(str(error))
    json.dump(result, sys.stdout)
    print()


if __name__ == "__main__":
    main()
