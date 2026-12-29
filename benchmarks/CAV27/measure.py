#!/usr/bin/env python3
"""measure.py TIMEOUT_S MEM_GB LOGFILE CMD... : run CMD, write its output to LOGFILE and
print "STATUS RC SECONDS MAXRSS_KB" with STATUS in {done, TO, OOM}."""
import os, resource, signal, subprocess, sys, time

timeout, mem_gb, log, cmd = float(sys.argv[1]), float(sys.argv[2]), sys.argv[3], sys.argv[4:]


def limit():
    if mem_gb > 0:
        b = int(mem_gb * 2 ** 30)
        resource.setrlimit(resource.RLIMIT_AS, (b, b))


with open(log, "w") as f:
    t0 = time.monotonic()
    p = subprocess.Popen(cmd, stdout=f, stderr=subprocess.STDOUT, preexec_fn=limit,
                         start_new_session=True)
    timed_out = False
    while True:
        pid, status, ru = os.wait4(p.pid, os.WNOHANG)
        if pid:
            break
        if time.monotonic() - t0 > timeout:
            timed_out = True
            os.killpg(p.pid, signal.SIGKILL)
            _, status, ru = os.wait4(p.pid, 0)
            break
        time.sleep(0.01)
    wall = time.monotonic() - t0
rc = os.waitstatus_to_exitcode(status)
text = open(log, errors="replace").read()
if timed_out:
    kind = "TO"
elif rc == -signal.SIGKILL or "bad_alloc" in text or "Cannot allocate" in text:
    kind = "OOM"
else:
    kind = "done"
print(kind, rc, f"{wall:.3f}", ru.ru_maxrss)
