import os, subprocess, tempfile

env = os.environ.copy()
env["PATH"] = os.path.expanduser("~/.elan/bin") + ":" + env.get("PATH", "")

# Check forbidden tokens in Wave4Records.lean on VM #1
src_path = "/content/pu2_w4/lean/PU2/Wave4Records.lean"
with open(src_path, "rb") as f:
    raw = f.read()
import hashlib, re
print("VM1 Wave4Records.lean sha256:", hashlib.sha256(raw).hexdigest(), flush=True)
print("VM1 OneDTower.olean exists:", os.path.exists("/content/pu2_w4/lean/.lake/build/lib/lean/PU2/OneDTower.olean"), flush=True)
text = raw.decode("utf-8")
for tok in ["sorry", "admit", "axiom", "native_decide", "unsafe"]:
    hits_all = [i+1 for i, line in enumerate(text.splitlines()) if re.search(r'\b' + tok + r'\b', line)]
    print(f"token {tok!r} (all lines): {hits_all}", flush=True)

# Run #print axioms on all flagship theorems of Parts 0-4 using lean --stdin
check_code = """
import PU2.Wave4Records
#print axioms PU2.posSemidef_seamLiftOp
#print axioms PU2.isFF1DPeriodicQ_seamLiftOp_iff
#print axioms PU2.qudit_1d_periodic_exponential_lower
#print axioms PU2.qudit_1d_periodic_exponential_with_open_sep
#print axioms PU2.diag_2d_open_exact_linear_wang
#print axioms PU2.diag_2d_open_small_d_records
#print axioms PU2.diag_2d_periodic_qutrit_lower_5_with_open_sep
#print axioms PU2.diag_2d_periodic_d5_lower_7_with_open_sep
"""
res = subprocess.run(
    ["lake", "env", "lean", "--stdin"],
    cwd="/content/pu2_w4/lean",
    env=env,
    input=check_code,
    capture_output=True,
    text=True,
)
print("exit:", res.returncode)
print(res.stdout)
if res.stderr:
    print("STDERR:", res.stderr)
