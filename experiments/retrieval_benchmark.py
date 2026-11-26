"""Replay fixed lemma lookups against two pinned source collections. No proof files are searched."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
CASES = [
    ("even perfect number", ["perfect", "mersenne"], "eq_two_pow_mul_prime_mersenne_of_even_perfect"),
    ("Jacobson intersection", ["iInf_pow", "jacobson"], "Ideal.iInf_pow_smul_eq_bot_of_le_jacobson"),
    ("graph vertex relabeling", ["charpoly", "reindex"], "charpoly_reindex"),
    ("polynomial-time identity", ["isPolyTime", "id"], "isPolyTime_id"),
]
COLLECTIONS = {
    "mathlib": ["Mathlib"],
    "with_project_dependencies": ["Mathlib", "Archive", "FormalConjecturesForMathlib"],
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=5, help="count a hit within the first k declarations")
    args = parser.parse_args()
    if args.limit < 1:
        parser.error("limit must be positive")
    fc = Path(os.environ.get("OMA_FC", ROOT / ".oma/formal-conjectures"))
    revision = subprocess.check_output(["git", "-C", str(fc), "rev-parse", "HEAD"], text=True).strip()
    records = []
    for label, scopes in COLLECTIONS.items():
        scope_args = [value for scope in scopes for value in ("--scope", scope)]
        for problem, query, wanted in CASES:
            start = time.monotonic()
            result = subprocess.run([sys.executable, "-I", str(ROOT / "tools/find_lemma.py"),
                                     *scope_args, "--limit", str(args.limit), *query],
                                    text=True, capture_output=True)
            if result.returncode not in (0, 1):
                sys.exit(result.stderr or result.stdout or "retrieval failed")
            names = [line.rsplit("  ", 1)[1] for line in result.stdout.splitlines()]
            records.append({"collection": label, "case": problem, "query": query, "wanted": wanted,
                            "rank": names.index(wanted) + 1 if wanted in names else None,
                            "seconds": round(time.monotonic() - start, 3)})
    hits = {label: sum(r["collection"] == label and r["rank"] is not None for r in records)
            for label in COLLECTIONS}
    print(json.dumps({"formal_conjectures_commit": revision, "limit": args.limit,
                      "case_count": len(CASES), "hits": hits, "results": records}, indent=2))


if __name__ == "__main__":
    main()
