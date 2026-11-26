#!/usr/bin/env python3
"""Try tactics at a standalone tactic line in a Lean proof. The input stays intact."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path, help="trusted local proof or sketch")
    parser.add_argument("line", type=int, help="1-based standalone tactic line to replace")
    parser.add_argument("--tactic", action="append", default=[],
                        help="candidate tactic, repeat for alternatives (default: Lean's try?)")
    parser.add_argument("--timeout", type=int, default=180, help="maximum seconds for Lean")
    args = parser.parse_args()
    fc = Path(os.environ.get("OMA_FC", ROOT / ".oma/formal-conjectures")).resolve()
    if not (fc / "lean-toolchain").is_file():
        parser.error(f"missing pinned checkout at {fc}")
    source = args.file.read_text()
    lines = source.splitlines(keepends=True)
    if not 1 <= args.line <= len(lines) or args.timeout < 1:
        parser.error("line must exist and timeout must be positive")
    line = lines[args.line - 1]
    indent = line[:len(line) - len(line.lstrip(" "))]
    if not indent or not line.strip() or line.lstrip().startswith(("·", "--")):
        parser.error("select an indented standalone tactic, on its own line below any bullet")
    if any(not t.strip() or "\n" in t for t in args.tactic):
        parser.error("each candidate must be one nonempty line of Lean tactics")
    trial = [f"{indent}trace_state\n"]
    if args.tactic:
        trial.append(f"{indent}try? => attempt_all\n")
        trial.extend(f"{indent}  | {t}\n" for t in args.tactic)
    else:
        trial.append(f"{indent}try?\n")
    lines[args.line - 1] = "".join(trial)
    started = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="oma-probe-") as tmp:
        sketch = Path(tmp) / "Probe.lean"
        sketch.write_text("".join(lines))
        try:
            command = [sys.executable, "-I", str(ROOT / "tools/run_with_timeout.py"),
                       str(args.timeout), "lake", "env", "lean", str(sketch)]
            result = subprocess.run(command, cwd=fc, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, text=True)
            output, code = result.stdout, result.returncode
            if code == 124:
                output += "\nLean timed out.\n"
        except OSError as exc:
            parser.exit(2, f"could not run Lean: {exc}\n")
    output = output.replace(str(sketch), "Probe.lean")
    history = ROOT / ".oma" / "attempts" / args.file.stem
    history.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode="w", dir=history, prefix=f"{time.time_ns()}-",
                                     suffix=".json", delete=False) as log:
        json.dump({"file": str(args.file.resolve()), "line": args.line,
                   "source_sha256": hashlib.sha256(source.encode()).hexdigest(),
                   "toolchain": (fc / "lean-toolchain").read_text().strip(),
                   "tactics": args.tactic, "elapsed_seconds": round(time.monotonic() - started, 2),
                   "compiler_exit": code, "output": output}, log, ensure_ascii=False, indent=2)
    print(output, end="" if output.endswith("\n") else "\n")
    print(f"Probe log: {log.name}")
    return code


if __name__ == "__main__":
    raise SystemExit(main())
