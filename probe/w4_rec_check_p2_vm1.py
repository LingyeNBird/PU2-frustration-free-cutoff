import os, subprocess, time, hashlib, re

env = os.environ.copy()
env["PATH"] = os.path.expanduser("~/.elan/bin") + ":" + env.get("PATH", "")

src = "/content/pu2_w4/lean/PU2/Wave4RecordsPart2.lean"
olean = "/content/pu2_w4/lean/.lake/build/lib/lean/PU2/Wave4RecordsPart2.olean"
with open(src, "rb") as f:
    raw = f.read()
print("VM1 Wave4RecordsPart2.lean sha256:", hashlib.sha256(raw).hexdigest(), flush=True)
print("VM1 OneDTower.olean exists:", os.path.exists("/content/pu2_w4/lean/.lake/build/lib/lean/PU2/OneDTower.olean"), flush=True)
text = raw.decode("utf-8")
for tok in ["sorry", "admit", "axiom", "native_decide", "unsafe"]:
    hits = [i+1 for i, line in enumerate(text.splitlines()) if re.search(r'\b' + tok + r'\b', line)]
    print(f"token {tok!r} (all lines): {hits}", flush=True)

t0 = time.time()
log_path = "/tmp/w4_rec_p2_build.log"
with open(log_path, "w") as logf:
    proc = subprocess.Popen(
        ["timeout", "180", "lake", "build", "PU2.Wave4RecordsPart2"],
        cwd="/content/pu2_w4/lean",
        env=env,
        stdout=logf,
        stderr=subprocess.STDOUT,
        text=True,
    )
    while proc.poll() is None:
        time.sleep(15)
        if proc.poll() is None:
            print(f"[heartbeat] building PU2.Wave4RecordsPart2 ... {time.time()-t0:.1f}s", flush=True)

print(f"lake build exit={proc.returncode} in {time.time()-t0:.2f}s", flush=True)
with open(log_path) as f:
    out_lines = f.read().splitlines()
w_lines = []
for idx, l in enumerate(out_lines):
    if "Wave4RecordsPart2.lean" in l or "error:" in l:
        w_lines.append(l)
        if "error:" in l:
            for j in range(1, 7):
                if idx + j < len(out_lines):
                    w_lines.append("  | " + out_lines[idx + j])
print("Wave4RecordsPart2 / error lines:", len(w_lines), flush=True)
for l in w_lines[:80]:
    print(" ", l, flush=True)
if proc.returncode != 0 and len(w_lines) == 0:
    print("RAW tail:", flush=True)
    for l in out_lines[-25:]:
        print(" ", l, flush=True)
print("olean exists:", os.path.exists(olean), "size:", os.path.getsize(olean) if os.path.exists(olean) else 0, flush=True)

if proc.returncode == 0:
    check_code = """
import PU2.Wave4RecordsPart2
#print axioms PU2.diag_2d_periodic_d4_lower_7_with_open_sep
#print axioms PU2.diag_2d_periodic_d6_lower_11_with_open_sep
#print axioms PU2.diag_2d_periodic_small_d_records
#print axioms PU2.qudit_1d_periodic_iterated_exp_lower
#print axioms PU2.qudit_1d_periodic_double_exp_lower
#print axioms PU2.qudit_1d_periodic_tower_lower
#print axioms PU2.qudit_1d_periodic_tower_with_open_sep
#print axioms PU2.qudit_2d_periodic_tower_lower_from_1d
"""
    res = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        cwd="/content/pu2_w4/lean",
        env=env,
        input=check_code,
        capture_output=True,
        text=True,
    )
    print("axioms exit:", res.returncode, flush=True)
    print(res.stdout, flush=True)
    if res.stderr:
        print("STDERR:", res.stderr, flush=True)
