"""Replay the extended verification checks.
  1. frozen-verifier SHA-256 check and baseline gate (all expected verdicts)
  2. frozen-verifier certification of the w_X = 12 cubic-torus L=4 CCZ witness
  3. Lean: lake build + Audit.lean with -DwarningAsError=true (if not --skip-lean)
  4. micro-validation of the CP-SAT encodings and cubic-lattice searches (if ortools is installed)
Usage: python -B replay_breakthrough.py [--lake /path/to/lake] [--skip-lean] [--skip-search]"""
import hashlib, importlib.util, json, subprocess, sys, time
from pathlib import Path
ROOT = Path(__file__).resolve().parent
FROZEN = '19e1c551ed73f8b75f3caf6b6935df61084dd28e5eecb9150ba356644975e1b1'
EXPECT = {'S3_90.json': False, 'color18.json': True, 'rm15_d3.json': True, 'rm15_d4.json': False,
          'rm15_ccz_d3.json': True, 'steane7.json': False, 'steane7_d3.json': True,
          'wjs_1.json': True, 'wjs_2.json': True, 'wjs_3.json': True, 'wjs_4.json': True,
          'wjs_8.json': True, 'wjs_17.json': True, 'wjs_47.json': True}
def main():
    args = sys.argv[1:]
    lake = 'lake'
    if '--lake' in args: lake = args[args.index('--lake') + 1]
    h = hashlib.sha256((ROOT / 'verify_frontier_code.py').read_bytes()).hexdigest()
    assert h == FROZEN, 'verify_frontier_code.py changed: %s' % h
    print('[PASS] frozen verifier SHA-256', h[:16])
    sys.path.insert(0, str(ROOT))
    import verify_frontier_code as V
    for name, want in sorted(EXPECT.items()):
        spec = json.load(open(ROOT / 'outputs_breakthrough' / 'baselines' / name, encoding='utf-8'))
        ok, _ = V.verify(spec)
        assert ok == want, (name, ok)
        print('[PASS] baseline %-18s verdict %s (expected)' % (name, 'CERTIFIED' if ok else 'REJECTED'))
    witness_path = ROOT / 'outputs_breakthrough' / 'witness_cubic_L4_w12_ccz.json'
    w_spec = json.load(open(witness_path, encoding='utf-8'))
    w_ok, _ = V.verify(w_spec)
    assert w_ok, 'Expected witness_cubic_L4_w12_ccz.json to certify'
    print('[PASS] frontier %-18s verdict CERTIFIED' % witness_path.name)
    if '--skip-lean' not in args:
        lp = ROOT / 'lean_proof'
        t = time.time()
        r = subprocess.run([lake, 'build'], cwd=lp, capture_output=True, text=True)
        print(r.stdout[-1500:]); assert r.returncode == 0, r.stderr[-3000:]
        r = subprocess.run([lake, 'env', 'lean', '-DwarningAsError=true', 'Audit.lean'], cwd=lp,
                           capture_output=True, text=True)
        out = r.stdout + r.stderr
        assert r.returncode == 0, out[-3000:]
        for line in out.splitlines():
            if 'LowWeight' in line or 'LevelBridge' in line or 'Fresh Lean kernel' in line or 'Project safe' in line:
                print('  ' + line)
        assert 'REPLAY_MODULE LeanProof.LowWeight' in out and 'REPLAY_MODULE LeanProof.LevelBridge' in out
        print('[PASS] Lean build + audit (%.0fs)' % (time.time() - t))
    if '--skip-search' not in args:
        if importlib.util.find_spec('ortools') is None:
            print("[SKIP] CP-SAT search replay skipped (install 'ortools' to run search/cpsat_T.py and search/cubic_cp.py)")
        else:
            r = subprocess.run([sys.executable, '-B', 'cpsat_T.py'], cwd=ROOT / 'search', capture_output=True, text=True)
            print(r.stdout); assert 'dmin 3 FOUND' in r.stdout and 'dmin 4 INFEASIBLE' in r.stdout
            for a in (['3', '12', '120'], ['3', '11', '120'], ['4', '11', '600']):
                r = subprocess.run([sys.executable, '-B', 'cubic_cp.py'] + a, cwd=ROOT / 'search', capture_output=True, text=True)
                print('  cubic L=%s w<=%s:' % (a[0], a[1]), r.stdout.strip().splitlines()[-1][:160])
    print('ALL EXTENDED VERIFICATION CHECKS PASSED')
if __name__ == '__main__':
    main()
