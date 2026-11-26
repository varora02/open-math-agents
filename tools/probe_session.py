#!/usr/bin/env python3
"""Check Lean edits in a single language-server session.

Each verdict describes the whole edited document. The first edit loads the imports.
Batch mode returns 0 if any tactic elaborates without errors or reported holes.
Interactive mode checks the initial file, then accepts "check" to reread the saved
file and "quit" or EOF to exit. Its exit code reflects the latest checked version.
Both modes return 2 on session failure. Use the project checker for the axiom audit.
"""
import argparse
import asyncio
import hashlib
import json
import os
from pathlib import Path
import signal
import stat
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


def position(text, offset):
    """LSP lines are zero-based and columns count UTF-16 code units."""
    line_start = text.rfind("\n", 0, offset) + 1
    return {"line": text.count("\n", 0, offset),
            "character": len(text[line_start:offset].encode("utf-16-le")) // 2}


def changed_span(old, new):
    # Preserve the unchanged prefix, so Lean can reuse earlier declarations and imports.
    start = 0
    while start < min(len(old), len(new)) and old[start] == new[start]:
        start += 1
    i, j = len(old), len(new)
    while i > start and j > start and old[i - 1] == new[j - 1]:
        i -= 1
        j -= 1
    return {"range": {"start": position(old, start), "end": position(old, i)}, "text": new[start:j]}


async def saved_versions(args, raw):
    previous = None
    transport = None
    try:
        mode = os.fstat(sys.stdin.fileno()).st_mode
        if sys.stdin.isatty() or stat.S_ISFIFO(mode) or stat.S_ISSOCK(mode):
            reader = asyncio.StreamReader()
            transport, _ = await asyncio.get_running_loop().connect_read_pipe(
                lambda: asyncio.StreamReaderProtocol(reader), sys.stdin.buffer)
        while True:
            text = raw.decode("utf-8").replace("\r\n", "\n")
            if text != previous:
                change = changed_span(previous, text) if previous is not None else None
                yield text, change, {"file_sha256": hashlib.sha256(raw).hexdigest()}
                previous = text
            else:
                print("Unchanged since last check.", flush=True)
            while True:
                print("Awaiting check or quit.", flush=True)
                command = await reader.readline() if transport else sys.stdin.buffer.readline()
                if not command or command.strip() == b"quit":
                    return
                if command.strip() != b"check":
                    print("Unknown command. Use check or quit.", flush=True)
                    continue
                try:
                    raw = args.file.read_bytes()
                    raw.decode("utf-8")
                except (OSError, UnicodeError) as error:
                    print(f"Cannot read saved file: {error}", flush=True)
                    continue
                break
    finally:
        if transport:
            transport.close()


async def tactic_versions(args, raw, indent):
    lines = raw.decode().replace("\r\n", "\n").splitlines(keepends=True)
    index = args.line - 1
    for tactic in args.tactic:
        previous = lines[index].rstrip("\n")
        line = indent + tactic
        lines[index] = line + ("\n" if lines[index].endswith("\n") else "")
        edit_range = {"start": {"line": index, "character": 0},
                      "end": {"line": index, "character": len(previous.encode("utf-16-le")) // 2}}
        yield "".join(lines), {"range": edit_range, "text": line}, {"tactic": tactic}


async def run(args, fc, raw, indent, uri, log, stderr):
    started = time.monotonic()
    proc = await asyncio.create_subprocess_exec(
        "lake", "env", "lean", "--server", cwd=fc, stdin=asyncio.subprocess.PIPE,
        stdout=asyncio.subprocess.PIPE, stderr=stderr, start_new_session=True)
    version = 0
    versions = saved_versions(args, raw) if args.interactive else tactic_versions(args, raw, indent)
    try:
        send(proc, "initialize", {"processId": os.getpid(), "rootUri": fc.as_uri(),
                                  "capabilities": {}}, 0)
        log["phase"] = "initialize"
        await asyncio.wait_for(wait_reply(proc, 0), args.timeout)
        send(proc, "initialized", {})
        log["startup_seconds"] = round(time.monotonic() - started, 3)
        async for text, change, metadata in versions:
            version += 1
            log["phase"] = f"edit {version}"
            started = time.monotonic()
            doc = {"uri": uri, "version": version}
            if version == 1:
                send(proc, "textDocument/didOpen", {"textDocument": {
                    **doc, "languageId": "lean", "text": text}})
            else:
                send(proc, "textDocument/didChange", {"textDocument": doc, "contentChanges": [change]})
            send(proc, "textDocument/waitForDiagnostics", doc, version)
            diag = await asyncio.wait_for(wait_reply(proc, version, uri, version), args.timeout)
            errors = [d for d in diag if d.get("severity") == 1]
            sorry = any("declaration uses `sorry`" in d["message"] or
                        "declaration uses 'sorry'" in d["message"] for d in diag)
            status = "errors" if errors else "elaborated_with_sorry" if sorry else "elaborated"
            elapsed = round(time.monotonic() - started, 3)
            log["trials"].append({"version": version, **metadata, "status": status,
                                  "seconds": elapsed, "sha256": hashlib.sha256(text.encode()).hexdigest(),
                                  "diagnostics": diag})
            label = f"file_sha256={metadata['file_sha256']}" if args.interactive else metadata["tactic"]
            print(f"{version}: {status} ({elapsed}s)  {label}", flush=True)
            for error in errors:
                location = error["range"]["start"]
                prefix = f"{location['line'] + 1}:{location['character'] + 1}: " if args.interactive else ""
                print(prefix + error["message"], flush=True)
        log["phase"] = "complete"
    finally:
        await versions.aclose()
        # Lean's watchdog launches file workers in separate process groups. Its
        # shutdown handler kills and reaps them before replying.
        try:
            shutdown_id = version + 1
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


async def bounded_session(args, fc, raw, indent, uri, log, stderr):
    async def worker():
        try:
            await run(args, fc, raw, indent, uri, log, stderr)
        except TimeoutError:
            log["timeout_kind"] = "phase"
            raise

    try:
        await asyncio.wait_for(worker(), args.budget)
    except TimeoutError:
        # A cancelled worker is given time to reap its children before we return.
        log.setdefault("timeout_kind", "budget")
        raise


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path, help="trusted local Lean sketch")
    parser.add_argument("line", type=int, nargs="?", help="1-based standalone tactic line to replace")
    parser.add_argument("--interactive", action="store_true", help="recheck the saved file on each check command")
    parser.add_argument("--tactic", action="append", help="repeat for alternatives")
    parser.add_argument("--timeout", type=int, default=180, help="seconds per edit or initialization")
    parser.add_argument("--budget", type=int, help="total session seconds before shutdown, including startup and interactive waiting")
    args = parser.parse_args()
    if args.budget is not None and args.budget <= 0:
        parser.error("budget must be positive")
    fc = Path(os.environ.get("OMA_FC", ROOT / ".oma/formal-conjectures")).resolve()
    if not (fc / "lean-toolchain").is_file() or args.timeout <= 0:
        parser.error("a pinned OMA_FC checkout and a positive timeout are required")
    raw = args.file.read_bytes()
    log = {"file": str(args.file.resolve()), "source_sha256": hashlib.sha256(raw).hexdigest(),
           "toolchain": (fc / "lean-toolchain").read_text().strip(), "trials": []}
    indent = None
    if args.interactive:
        if args.line is not None or args.tactic:
            parser.error("--interactive takes a file without a line number or --tactic")
        log["mode"] = "interactive"
    else:
        lines = raw.decode().replace("\r\n", "\n").splitlines(keepends=True)
        if args.line is None or not 1 <= args.line <= len(lines) or not args.tactic:
            parser.error("select a line in the input file and supply at least one --tactic")
        original = lines[args.line - 1]
        indent = original[:len(original) - len(original.lstrip(" "))]
        if not indent or not original.strip() or original.lstrip().startswith(("·", "--")):
            parser.error("select an indented standalone tactic below any bullet")
        if any(not t.strip() or len(t.splitlines()) != 1 or "\n" in t or "\r" in t for t in args.tactic):
            parser.error("each tactic must occupy one nonempty line")
        log["line"] = args.line
    with tempfile.NamedTemporaryFile(prefix="OMAProbe", suffix=".lean", dir=fc) as scratch, \
            tempfile.TemporaryFile() as stderr:
        uri = Path(scratch.name).as_uri()
        try:
            started = time.monotonic()
            asyncio.run(bounded_session(args, fc, raw, indent, uri, log, stderr))
        except (TimeoutError, OSError, asyncio.IncompleteReadError, RuntimeError) as exc:
            stderr.seek(0)
            if isinstance(exc, TimeoutError):
                if log.get("timeout_kind") == "budget":
                    log["failure"] = f"total budget of {args.budget}s expired during {log.get('phase', 'startup')}"
                else:
                    log["failure"] = f"{log.get('phase', 'startup')} exceeded {args.timeout}s"
            else:
                log["failure"] = f"{type(exc).__name__}: {exc}"
            log["stderr"] = stderr.read()[-2000:].decode(errors="replace")
            print(f"Session failed after {len(log['trials'])} completed edits: {log['failure']}", file=sys.stderr)
            if log["stderr"]:
                print(log["stderr"], file=sys.stderr)
    log["session_seconds"] = round(time.monotonic() - started, 3)
    log["budget_seconds"] = args.budget
    history = ROOT / ".oma/attempts" / args.file.stem
    history.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode="w", dir=history, prefix="session-", suffix=".json", delete=False) as output:
        json.dump(log, output, indent=2, ensure_ascii=False)
    print(f"Probe log: {output.name}")
    if "failure" in log:
        return 2
    trials = log["trials"][-1:] if args.interactive else log["trials"]
    return 0 if any(t["status"] == "elaborated" for t in trials) else 1


if __name__ == "__main__":
    raise SystemExit(main())
