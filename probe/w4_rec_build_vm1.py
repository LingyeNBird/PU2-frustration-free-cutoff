import os, subprocess, threading, time, sys

env = os.environ.copy()
env["PATH"] = os.path.expanduser("~/.elan/bin") + ":" + env.get("PATH", "")

t0 = time.time()
done = threading.Event()
def hb():
    while not done.wait(15.0):
        print(f"[heartbeat {time.time() - t0:.1f}s] lake build PU2.Wave4Records running...", flush=True)

th = threading.Thread(target=hb, daemon=True)
th.start()
try:
    p = subprocess.Popen(
        ["lake", "build", "PU2.Wave4Records"],
        cwd="/content/pu2_w4/lean",
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    for line in p.stdout:
        print(line, end="", flush=True)
    rc = p.wait()
finally:
    done.set()
print(f"\n[build finished in {time.time() - t0:.1f}s] exit_code={rc}", flush=True)
if rc != 0:
    sys.exit(rc)
