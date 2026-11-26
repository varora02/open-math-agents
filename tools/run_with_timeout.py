#!/usr/bin/env python3
"""Run a command with a wall-clock limit, including its child processes."""
import os
import signal
import subprocess
import sys


def main():
    seconds = int(sys.argv[1])
    process = subprocess.Popen(sys.argv[2:], start_new_session=True)
    try:
        status = process.wait(timeout=seconds)
    except (subprocess.TimeoutExpired, KeyboardInterrupt) as error:
        try:
            os.killpg(process.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        process.wait()
        return 124 if isinstance(error, subprocess.TimeoutExpired) else 130
    return status if status >= 0 else 128 - status


if __name__ == "__main__":
    raise SystemExit(main())
