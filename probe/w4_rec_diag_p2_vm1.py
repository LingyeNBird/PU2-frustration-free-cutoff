import os, subprocess, time

env = os.environ.copy()
env["PATH"] = os.path.expanduser("~/.elan/bin") + ":" + env.get("PATH", "")

t0 = time.time()
res = subprocess.run(
    ["timeout", "45", "lake", "env", "lean", "-Dprofiler=true", "PU2/Wave4RecordsPart2.lean"],
    cwd="/content/pu2_w4/lean",
    env=env,
    capture_output=True,
    text=True,
)
print(f"exit={res.returncode} in {time.time()-t0:.2f}s", flush=True)
print("--- STDOUT (last 60 lines) ---", flush=True)
for l in res.stdout.splitlines()[-60:]:
    print(l, flush=True)
print("--- STDERR (last 60 lines) ---", flush=True)
for l in res.stderr.splitlines()[-60:]:
    print(l, flush=True)
