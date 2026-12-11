# Run a script under a runtime audit hook that records every file opened (path, mode/flags) and every
# subprocess spawned; forked workers inherit the hook and append to the same log through a raw fd.
import sys, os, runpy
log = sys.argv[1]; script = sys.argv[2]; args = sys.argv[3:]
fd = os.open(log, os.O_WRONLY | os.O_CREAT | os.O_APPEND, 0o644)
busy = [False]
def hook(ev, a):
    if busy[0]: return
    if ev in ('open', 'subprocess.Popen', 'os.exec', 'os.posix_spawn', 'os.system', 'shutil.copyfile', 'os.remove', 'os.rename'):
        busy[0] = True
        try:
            p = a[0] if a else ''
            if isinstance(p, int): return
            mode = a[1] if len(a) > 1 else ''
            os.write(fd, f'{os.getpid()}\t{ev}\t{p}\t{mode}\n'.encode())
        finally:
            busy[0] = False
sys.addaudithook(hook)
sys.argv = [script] + args
sys.path.insert(0, os.path.dirname(os.path.abspath(script)))
runpy.run_path(script, run_name='__main__')
