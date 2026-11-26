#!/usr/bin/env python3
"""Try independent one-line tactic edits in a single Lean language-server session.

Each verdict describes the whole edited document. The first edit loads the imports.
Exit 0 if any version elaborates without errors or reported holes, 1 if none do,
and 2 on session failure. Use the project checker for a submission's axiom audit.
"""
import argparse
import asyncio
import hashlib
import json
import os
from pathlib import Path
import signal
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]


def send(proc, method, params, request_id=None):
    message = {"jsonrpc": "2.0", "method": method, "params": params}
    if request_id is not None:
        message["id"] = request_id
    body = json.dumps(message, ensure_ascii=False).encode()
    proc.stdin.write(f"Content-Length: {len(body)}\r\n\r\n".encode() + body)


async def wait_reply(proc, request_id, uri=None, version=None):
    diagnostics = []
    while True:
        headers = (await proc.stdout.readuntil(b"\r\n\r\n")).decode("ascii")
        fields = dict(line.split(":", 1) for line in headers.strip().splitlines())
        body = await proc.stdout.readexactly(int(fields["Content-Length"]))
        message = json.loads(body)
        if message.get("method") == "textDocument/publishDiagnostics":
            params = message["params"]
            if params["uri"] == uri and params.get("version") == version:
                # With default client capabilities each notification is a full replacement.
                diagnostics = params["diagnostics"]
        if message.get("id") == request_id and "method" not in message:
            if "error" in message:
                raise RuntimeError(message["error"]["message"])
            return diagnostics


async def run(args, fc, lines, indent, uri, log, stderr):
    started = time.monotonic()
    proc = await asyncio.create_subprocess_exec(
        "lake", "env", "lean", "--server", cwd=fc, stdin=asyncio.subprocess.PIPE,
        stdout=asyncio.subprocess.PIPE, stderr=stderr, start_new_session=True)
    try:
        send(proc, "initialize", {"processId": os.getpid(), "rootUri": fc.as_uri(),
                                  "capabilities": {}}, 0)
        log["phase"] = "initialize"
        await asyncio.wait_for(wait_reply(proc, 0), args.timeout)
        send(proc, "initialized", {})
        log["startup_seconds"] = round(time.monotonic() - started, 3)
        index = args.line - 1
        for version, tactic in enumerate(args.tactic, start=1):
            log["phase"] = f"edit {version}"
            started = time.monotonic()
            previous = lines[index].rstrip("\n")
            line = indent + tactic
            lines[index] = line + ("\n" if lines[index].endswith("\n") else "")
            text = "".join(lines)
            doc = {"uri": uri, "version": version}
            if version == 1:
                send(proc, "textDocument/didOpen", {"textDocument": {
                    **doc, "languageId": "lean", "text": text}})
            else:
                # The pinned server uses LSP's default UTF-16 character offsets.
                edit_range = {"start": {"line": index, "character": 0}, "end": {
                    "line": index, "character": len(previous.encode("utf-16-le")) // 2}}
                send(proc, "textDocument/didChange", {"textDocument": doc,
                     "contentChanges": [{"range": edit_range, "text": line}]})
            send(proc, "textDocument/waitForDiagnostics", doc, version)
            diag = await asyncio.wait_for(wait_reply(proc, version, uri, version), args.timeout)
            errors = [d for d in diag if d.get("severity") == 1]
            sorry = any("declaration uses `sorry`" in d["message"] or
                        "declaration uses 'sorry'" in d["message"] for d in diag)
            status = "errors" if errors else "elaborated_with_sorry" if sorry else "elaborated"
            elapsed = round(time.monotonic() - started, 3)
            log["trials"].append({"version": version, "tactic": tactic, "status": status,
                                  "seconds": elapsed, "sha256": hashlib.sha256(text.encode()).hexdigest(),
                                  "diagnostics": diag})
            print(f"{version}: {status} ({elapsed}s)  {tactic}", flush=True)
            for error in errors:
                print(error["message"], flush=True)
        log["phase"] = "complete"
    finally:
        # Lean's watchdog launches file workers in separate process groups. Its
        # shutdown handler kills and reaps them before replying.
        try:
            shutdown_id = len(args.tactic) + 1
            send(proc, "shutdown", None, shutdown_id)
            await asyncio.wait_for(wait_reply(proc, shutdown_id), 5)
            proc.stdin.close()
            await asyncio.wait_for(proc.wait(), 5)
        except (TimeoutError, asyncio.IncompleteReadError, OSError, RuntimeError):
            try:
                os.killpg(proc.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            await proc.wait()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path, help="trusted local Lean sketch")
    parser.add_argument("line", type=int, help="1-based standalone tactic line to replace")
    parser.add_argument("--tactic", action="append", required=True, help="repeat for alternatives")
    parser.add_argument("--timeout", type=int, default=180, help="seconds per edit or initialization")
    args = parser.parse_args()
    fc = Path(os.environ.get("OMA_FC", ROOT / ".oma/formal-conjectures")).resolve()
    if not (fc / "lean-toolchain").is_file() or args.timeout <= 0:
        parser.error("a pinned OMA_FC checkout and a positive timeout are required")
    raw = args.file.read_bytes()
    lines = raw.decode().replace("\r\n", "\n").splitlines(keepends=True)
    if not 1 <= args.line <= len(lines):
        parser.error("select a line in the input file")
    original = lines[args.line - 1]
    indent = original[:len(original) - len(original.lstrip(" "))]
    if not indent or not original.strip() or original.lstrip().startswith(("·", "--")):
        parser.error("select an indented standalone tactic below any bullet")
    if any(not t.strip() or len(t.splitlines()) != 1 or "\n" in t or "\r" in t for t in args.tactic):
        parser.error("each tactic must occupy one nonempty line")
    log = {"file": str(args.file.resolve()), "source_sha256": hashlib.sha256(raw).hexdigest(),
           "toolchain": (fc / "lean-toolchain").read_text().strip(), "line": args.line, "trials": []}
    with tempfile.NamedTemporaryFile(prefix="OMAProbe", suffix=".lean", dir=fc) as scratch, \
            tempfile.TemporaryFile() as stderr:
        uri = Path(scratch.name).as_uri()
        try:
            asyncio.run(run(args, fc, lines, indent, uri, log, stderr))
        except (TimeoutError, OSError, asyncio.IncompleteReadError, RuntimeError) as exc:
            stderr.seek(0)
            if isinstance(exc, TimeoutError):
                log["failure"] = f"{log.get('phase', 'startup')} exceeded {args.timeout}s"
            else:
                log["failure"] = f"{type(exc).__name__}: {exc}"
            log["stderr"] = stderr.read()[-2000:].decode(errors="replace")
            print(f"Session failed after {len(log['trials'])} completed edits: {log['failure']}", file=sys.stderr)
            if log["stderr"]:
                print(log["stderr"], file=sys.stderr)
    history = ROOT / ".oma/attempts" / args.file.stem
    history.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode="w", dir=history, prefix="session-", suffix=".json", delete=False) as output:
        json.dump(log, output, indent=2, ensure_ascii=False)
    print(f"Probe log: {output.name}")
    if "failure" in log:
        return 2
    return 0 if any(t["status"] == "elaborated" for t in log["trials"]) else 1


if __name__ == "__main__":
    raise SystemExit(main())
