"""Run a Python script under an audit hook that logs every file open / exec / network event.

Usage: python3 -B -I audit_open.py LOG SCRIPT [ARGS...]
The log fd is opened before the hook is installed and is inherited by forked workers.
"""
import os
import runpy
import sys

LOG = os.open(sys.argv[1], os.O_WRONLY | os.O_CREAT | os.O_APPEND, 0o644)
EVENTS = {"open", "os.listdir", "os.scandir", "os.rename", "os.remove", "os.unlink", "os.mkdir",
          "shutil.copyfile", "shutil.rmtree", "subprocess.Popen", "os.exec", "os.posix_spawn",
          "os.system", "os.fork", "socket.connect", "socket.getaddrinfo", "urllib.Request",
          "import"}


def hook(ev, args):
    if ev in EVENTS:
        try:
            a0 = args[0] if args else None
            rest = args[1:3] if ev == "open" else ()
            os.write(LOG, f"{os.getpid()}\t{ev}\t{a0!r}\t{rest!r}\n".encode())
        except Exception:
            pass


sys.addaudithook(hook)
script = sys.argv[2]
sys.argv = sys.argv[2:]
runpy.run_path(script, run_name="__main__")
