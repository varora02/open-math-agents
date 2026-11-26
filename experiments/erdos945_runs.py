"""Compute exact longest runs of distinct divisor counts for Erdős 945."""
from array import array
from math import isqrt


def divisor_counts(limit):
    counts = array("I", [0]) * (limit + 1)
    for divisor in range(1, limit + 1):
        for multiple in range(divisor, limit + 1, divisor):
            counts[multiple] += 1
    return counts


def longest_distinct_runs(values):
    """Yield the endpoint and a longest distinct run seen in the 1-indexed sequence."""
    last_seen = {}
    left = 1
    best_left, best_right = 1, 0
    for right in range(1, len(values)):
        value = values[right]
        left = max(left, last_seen.get(value, 0) + 1)
        last_seen[value] = right
        if right - left > best_right - best_left:
            best_left, best_right = left, right
        yield right, best_left, best_right


def main():
    limits = {100, 1000, 10000, 100000, 1000000}
    counts = divisor_counts(max(limits))
    brute_best = 0
    for end, left, right in longest_distinct_runs(counts):
        length = right - left + 1
        if end <= 500:
            root = isqrt(end)
            pairs = sum(end % divisor == 0 for divisor in range(1, root + 1))
            assert counts[end] == 2 * pairs - (root * root == end)
            seen = set()
            for pos in range(end, 0, -1):
                if counts[pos] in seen:
                    break
                seen.add(counts[pos])
            brute_best = max(brute_best, len(seen))
            assert length == brute_best
        if end in limits:
            witness = counts[left:right + 1]
            assert len(set(witness)) == length
            print(f"F({end}) = {length}, interval [{left}, {right}], counts {list(witness)}")


if __name__ == "__main__":
    main()
