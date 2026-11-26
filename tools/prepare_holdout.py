"""Create matched baseline and harness workspaces from a Git revision, without reading reference proofs."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def git_bytes(*args):
    return subprocess.check_output(["git", "-C", str(ROOT), *args])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", help="warmup ID in the pinned catalogue")
    parser.add_argument("destination", type=Path, help="new directory with an existing parent")
    parser.add_argument("--ref", default="HEAD", help="frozen revision containing the checker and catalogue")
    args = parser.parse_args()
    dest = args.destination.resolve()
    if dest.exists() or not dest.parent.is_dir():
        parser.error("choose a new directory in an existing parent")
    try:
        revision = git_bytes("rev-parse", "--verify", f"{args.ref}^{{commit}}").decode().strip()
        files = {p: git_bytes("show", f"{revision}:{p}") for p in
                 ("tools/check.sh", "tools/lint.py", "data/catalog.json")}
        # The official checker invokes timeout; provide a portable runner for macOS.
        files["bin/timeout"] = (ROOT / "tools/run_with_timeout.py").read_bytes()
        catalogue = json.loads(files["data/catalog.json"])
        target = next((p for p in catalogue["problems"] if p["id"] == args.target), None)
        if target is None or target["kind"] != "warmup":
            parser.error("target must be a warmup in this catalogue")
        proof = f"proofs/{target['id']}.lean"
        files[proof] = (f"import {target['module']}\n\n"
                        f"theorem OMA.solution : type_of% @{target['decl']} := by\n  sorry\n").encode()
        files["Inspect.lean"] = (f"import {target['module']}\n\n"
                                 "/-! Print the universe parameters of the catalogue target. -/\n\n"
                                 "set_option pp.universes true in\n"
                                 f"#check @{target['decl']}\n").encode()
        manifest = {"target": target["id"], "module": target["module"], "checker_rev": revision,
                    "formal_conjectures_rev": catalogue["meta"]["upstreamCommit"],
                    "sha256": {name: hashlib.sha256(data).hexdigest() for name, data in files.items()}}
        with tempfile.TemporaryDirectory(dir=dest.parent) as tmp:
            staging = Path(tmp) / "trial"
            for arm in ("baseline", "harness"):
                for name, data in files.items():
                    path = staging / arm / name
                    path.parent.mkdir(parents=True, exist_ok=True)
                    path.write_bytes(data)
                    if name in ("tools/check.sh", "bin/timeout"):
                        path.chmod(0o755)
            (staging / "trial.json").write_text(json.dumps(manifest, indent=2) + "\n")
            staging.rename(dest)
    except (OSError, subprocess.CalledProcessError, KeyError) as exc:
        parser.exit(2, f"could not prepare holdout: {exc}\n")
    print(dest / "trial.json")


if __name__ == "__main__":
    main()
