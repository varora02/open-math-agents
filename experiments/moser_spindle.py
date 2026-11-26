"""Verify the planar Moser spindle exactly. Run with python3 -I experiments/moser_spindle.py.

With the common denominator 12, each point is (a√3+b√11, c+d√33)/12.
A, B, C, D form two equilateral triangles sharing CD. Rotate B, C, D
about A by the angle with cosine 5/6 and sine √11/6 to get E, F, G.
"""
from itertools import combinations


POINTS = {
    "A": (0, 0, 0, 0),
    "B": (12, 0, 0, 0),
    "C": (6, 0, 6, 0),
    "D": (6, 0, -6, 0),
    "E": (10, 0, 0, 2),
    "F": (5, -1, 5, 1),
    "G": (5, 1, -5, 1),
}


def squared_distance_numerator(first, second):
    """Return integer coefficients (p, q) for squared distance (p + q√33)/144."""
    a, b, c, d = (x - y for x, y in zip(first, second))
    return 3*a*a + 11*b*b + c*c + 33*d*d, 2*(a*b + c*d)


def verify():
    distances = {
        (u, v): squared_distance_numerator(POINTS[u], POINTS[v])
        for u, v in combinations(POINTS, 2)
    }
    # √33 is irrational, so equality with zero or one is coefficientwise.
    if (0, 0) in distances.values():
        raise ValueError("coincident vertices")
    edges = {pair for pair, value in distances.items() if value == (144, 0)}
    expected = {tuple(edge) for edge in "AC AD AF AG BC BD BE CD EF EG FG".split()}
    if edges != expected:
        raise ValueError(f"edge mismatch: {sorted(edges ^ expected)}")
    triples = list(combinations(POINTS, 3))
    for triple in triples:
        if not any(pair in edges for pair in combinations(triple, 2)):
            raise ValueError(f"independent triple: {triple}")
    witness = ("A", "B")
    if distances[witness] == (144, 0):
        raise ValueError("claimed independent pair is adjacent")
    print(f"{len(POINTS)} distinct vertices; {len(distances)} exact squared distances")
    print(f"{len(edges)} unit edges: " + " ".join("".join(e) for e in sorted(edges)))
    print(f"All {len(triples)} triples contain a unit edge.")
    print(f"Independence number = 2; independent pair AB has squared distance {distances[witness][0] // 144}.")


if __name__ == "__main__":
    verify()
