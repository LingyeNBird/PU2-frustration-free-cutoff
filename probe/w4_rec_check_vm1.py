import os, subprocess, time, sys, hashlib

env = os.environ.copy()
env["PATH"] = os.path.expanduser("~/.elan/bin") + ":" + env.get("PATH", "")

olean = "/content/pu2_w4/lean/.lake/build/lib/lean/PU2/Wave4Records.olean"
src = "/content/pu2_w4/lean/PU2/Wave4Records.lean"
print("src mtime:", os.path.getmtime(src) if os.path.exists(src) else None, flush=True)
if os.path.exists(src):
    with open(src, "rb") as f:
        print("src sha256:", hashlib.sha256(f.read()).hexdigest(), flush=True)
print("olean mtime:", os.path.getmtime(olean) if os.path.exists(olean) else None, flush=True)

t0 = time.time()
proc = subprocess.Popen(
    ["lake", "build", "PU2.Wave4Records"],
    cwd="/content/pu2_w4/lean",
    env=env,
    stdout=subprocess.PIPE,
    stderr=subprocess.PIPE,
    text=True,
)
while proc.poll() is None:
    time.sleep(15)
    if proc.poll() is None:
        print(f"[heartbeat] building PU2.Wave4Records ... {time.time()-t0:.1f}s", flush=True)

stdout, stderr = proc.communicate()
print(f"lake build exit={proc.returncode} in {time.time()-t0:.2f}s", flush=True)
out_lines = (stdout + "\n" + stderr).splitlines()
w_lines = []
for idx, l in enumerate(out_lines):
    if "Wave4Records.lean" in l or "error:" in l:
        w_lines.append(l)
        if "error:" in l:
            for j in range(1, 7):
                if idx + j < len(out_lines):
                    w_lines.append("  | " + out_lines[idx + j])
print("Wave4Records / error lines:", len(w_lines), flush=True)
for l in w_lines[:100]:
    print(" ", l, flush=True)
print("olean exists after:", os.path.exists(olean), "size:", os.path.getsize(olean) if os.path.exists(olean) else 0, flush=True)
