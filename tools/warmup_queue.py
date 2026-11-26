#!/usr/bin/env python3
"""List catalogue warmups without a merged proof or an open PR modifying their proof path."""
import argparse
from datetime import datetime, timezone
import json
from pathlib import Path
import subprocess
import time

ROOT = Path(__file__).resolve().parents[1]
UPSTREAM = "GuillaumeBAUD-coder/open-math-agents"
PULL_QUERY = """
query($owner: String!, $name: String!, $endCursor: String) {
  repository(owner: $owner, name: $name) {
    pullRequests(first: 50, states: OPEN, after: $endCursor, orderBy: {field: CREATED_AT, direction: ASC}) {
      pageInfo { hasNextPage endCursor }
      nodes { number files(first: 100) { totalCount nodes { path } } }
    }
  }
}"""


def api(*args):
    return json.loads(subprocess.check_output(["gh", "api", *args], text=True))


def github_state(repo):
    started = datetime.now(timezone.utc).isoformat()
    owner, name = repo.split("/")
    tree = api(f"repos/{repo}/git/trees/main?recursive=1")
    if tree["truncated"]:
        raise ValueError("GitHub returned a truncated tree; coverage would be incomplete")
    merged = {e["path"] for e in tree["tree"] if e["type"] == "blob" and e["path"].startswith("proofs/")}
    pages = api("graphql", "--paginate", "--slurp", "-f", f"query={PULL_QUERY}",
                "-f", f"owner={owner}", "-f", f"name={name}")
    pending = {}
    for page in pages:
        for pr in page["data"]["repository"]["pullRequests"]["nodes"]:
            files = pr["files"]
            paths = [f["path"] for f in files["nodes"]]
            if len(paths) < files["totalCount"]:
                rest = api("--paginate", "--slurp", f"repos/{repo}/pulls/{pr['number']}/files?per_page=100")
                paths = [f["filename"] for batch in rest for f in batch]
                if len(paths) != files["totalCount"]:
                    raise ValueError(f"incomplete file list for PR #{pr['number']}")
            for path in paths:
                if path.startswith("proofs/"):
                    pending.setdefault(path, []).append(pr["number"])
    return {"repo": repo, "started_utc": started, "tree": tree["sha"],
            "merged": sorted(merged), "pending": pending}



def target_status(state, targets):
    merged = set(state["merged"])
    pending = state["pending"]
    result = {}
    for target in targets:
        path = f"proofs/{target}.lean"
        prs = pending.get(path, [])
        status = "merged" if path in merged else "open_pr" if prs else "no_proof_file_or_pr"
        result[target] = {"status": status, "open_prs": prs}
    return {"snapshot_started_utc": state["started_utc"], "tree": state["tree"], "targets": result}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--catalog", type=Path, default=ROOT / "data/catalog.json")
    parser.add_argument("--repo", default=UPSTREAM)
    parser.add_argument("--field", help="case-insensitive substring of the catalogue field")
    parser.add_argument("--limit", type=int, default=12)
    parser.add_argument("--target", action="append", help="report current file coverage for this id; repeatable")
    parser.add_argument("--watch", type=int, metavar="SECONDS",
                        help="poll named targets and exit when a proof or a competing PR appears")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--save", type=Path, help="save this GitHub snapshot for offline replay")
    mode.add_argument("--replay", type=Path, help="use an existing snapshot")
    args = parser.parse_args()
    if args.limit < 1:
        parser.error("limit must be positive")
    if args.watch is not None and (args.watch <= 0 or not args.target or args.replay):
        parser.error("--watch needs live --target values and a positive interval")
    try:
        state = json.loads(args.replay.read_text()) if args.replay else github_state(args.repo)
        if state["repo"] != args.repo:
            parser.error("snapshot belongs to a different repository")
        if args.save:
            args.save.write_text(json.dumps(state, indent=2) + "\n")
        catalogue = json.loads(args.catalog.read_text())["problems"]
        covered = set(state["merged"]) | set(state["pending"])
        if args.target:
            warmup_ids = {p["id"] for p in catalogue if p["kind"] == "warmup"}
            if unknown := set(args.target) - warmup_ids:
                parser.error("unknown warmup: " + ", ".join(sorted(unknown)))
            while True:
                report = target_status(state, args.target)
                print(json.dumps(report), flush=True)
                if not args.watch or any(t["status"] != "no_proof_file_or_pr" for t in report["targets"].values()):
                    return
                time.sleep(args.watch)
                state = github_state(args.repo)
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        parser.exit(2, f"could not obtain the shortlist: {error}\n")
    warmups = [p for p in catalogue if p["kind"] == "warmup" and
               (not args.field or any(args.field.casefold() in f.casefold() for f in p["fields"]))]
    candidates = sorted((p for p in warmups if f"proofs/{p['id']}.lean" not in covered),
                        key=lambda p: (p["difficulty"], p["id"]))
    print(json.dumps({"snapshot_started_utc": state["started_utc"], "tree": state["tree"],
                      "warmups": len(warmups), "uncovered": len(candidates),
                      "candidates": [{k: p[k] for k in ("id", "fields", "difficulty")}
                                     for p in candidates[:args.limit]]}, indent=2))


if __name__ == "__main__":
    main()
