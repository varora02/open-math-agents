#!/usr/bin/env python3
"""Find candidate Lean declarations in the pinned sources and local proof examples."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
SCOPES = ("Mathlib", "Archive", "FormalConjecturesForMathlib", "FormalConjectures", "proofs")
DECL = r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe)\s+)*(?:lemma|theorem|def|abbrev)\s+"
NAME = re.compile(DECL + r"([^\s({\[:]+)")


def query_tokens(term):
    # Lean names use both underscores and camel case.
    return set(re.findall(r"[^\W_]+", re.sub(r"(?<=[a-z])(?=[A-Z])", " ", term).casefold()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("terms", nargs="+", help="case-insensitive fragments of names, paths or declaration lines")
    parser.add_argument("--related", action="store_true",
                        help="if exact search fails, allow one missing identifier token")
    parser.add_argument("--repo", type=Path, default=ROOT, help="source for project proof examples")
    parser.add_argument("--limit", type=int, default=10)
    parser.add_argument("--scope", choices=SCOPES,
                        action="append", help="restrict retrieval; repeat to combine sources")
    args = parser.parse_args()
    if args.limit < 1:
        parser.error("limit must be positive")
    fc = Path(os.environ.get("OMA_FC", ROOT / ".oma/formal-conjectures")).resolve()
    lib = fc / ".lake/packages/mathlib"
    sources = {"Mathlib": lib / "Mathlib", "Archive": lib / "Archive",
               "FormalConjecturesForMathlib": fc / "FormalConjecturesForMathlib",
               "FormalConjectures": fc / "FormalConjectures", "proofs": args.repo.resolve() / "proofs"}
    terms = set(t.casefold() for t in args.terms)
    groups = [query_tokens(term) for term in args.terms]
    tokens = set.union(*groups)
    allow_related = args.related and len(tokens) >= 3
    matches, related = [], []
    for label, root in sources.items():
        if args.scope and label not in args.scope:
            continue
        if not root.is_dir():
            parser.exit(2, f"missing source directory: {root}\n")
        result = subprocess.run(["rg", "--no-heading", "--color", "never", "-n", "-g", "*.lean",
                                 DECL, "."], cwd=root, text=True, capture_output=True)
        if result.returncode not in (0, 1):
            parser.exit(2, result.stderr)
        for row in result.stdout.splitlines():
            file, number, line = row.split(":", 2)
            declaration = NAME.match(line)
            if declaration is None:
                continue
            name = declaration[1].casefold()
            relative = f"{label}/{file[2:]}"
            signature, path = line.casefold(), relative.casefold()
            location = (len(name), relative, int(number), declaration[1])
            if all(t in signature or t in path for t in terms):
                score = sum(5 if t in name else 2 if t in signature else 1 for t in terms)
                matches.append((-score, *location))
            elif allow_related:
                present = {t for t in tokens if t in signature or t in path}
                if len(present) >= len(tokens) - 1 and all(group & present for group in groups):
                    name_tokens = query_tokens(declaration[1])
                    source_tokens = query_tokens(line + " " + relative)
                    common = tokens & source_tokens
                    if len(common) >= len(tokens) - 1 and all(group & common for group in groups):
                        score = 10 * len(common) + 3 * len(tokens & name_tokens)
                        related.append((-score, *location))
    if not matches and related:
        print("No literal match. Showing declarations with related identifier tokens.", file=sys.stderr)
        matches = related
    for _, _, path, number, name in sorted(matches)[:args.limit]:
        print(f"{path}:{number}  {name}")
    return 0 if matches else 1


if __name__ == "__main__":
    sys.exit(main())
