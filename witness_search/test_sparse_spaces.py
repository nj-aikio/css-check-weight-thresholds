"""Search the low-weight-generated subspaces of WJS frontier stabilizers."""
import itertools
import json
from pathlib import Path
import importlib.util
from collections import Counter
import hashlib

source = Path(__file__).resolve().parents[1] / "replay_data" / "verify_qldpc_ccz.py"
if hashlib.sha256(source.read_bytes()).hexdigest() != "fdba51ec153e1eb9481e82a69e1e413cf9632d05fb58360044528086881c0ac5":
    raise ValueError("Frozen verifier checksum mismatch")
spec = importlib.util.spec_from_file_location("frozen", source)
f = importlib.util.module_from_spec(spec)
spec.loader.exec_module(f)

def span(basis):
    vectors = [0]
    for x in basis:
        vectors += [x ^ y for y in vectors]
    return vectors

def orth(rows, n):
    return list(f.kernel(f.echelon(rows), n))

def short_constraints(s, n):
    cols = [sum(((v >> i) & 1) << j for j,v in enumerate(s)) for i in range(n)]
    at = {}
    for i, a in enumerate(cols):
        at.setdefault(a, []).append(i)
    for i, a in enumerate(cols):
        if not a:
            yield 1 << i
        for j in at[a]:
            if j > i:
                yield (1 << i) ^ (1 << j)
        for j in range(i+1,n):
            for k in at.get(a ^ cols[j], ()):
                if k>j:
                    yield (1 << i) ^ (1 << j) ^ (1 << k)

def analyze(label, s, n, count):
    # Degenerate supports, repeated columns and triples are included here.
    distance_checks = f.independent(short_constraints(s,n))
    if n-len(distance_checks)==len(s):
        count['distance alone forces V = S'] += 1
        return
    constraints = distance_checks + [x & y for x in s for y in s]
    w = orth(constraints,n)
    q = f.quotient(constraints,s,n)
    partial_tensor = any(f.parity(x&y&z) for x,y,z in itertools.combinations_with_replacement(w,3))
    if not partial_tensor:
        count['trilinear form zero over all possible normalizers'] += 1
        return
    if len(q) > 12:
        print(label, 'large extension space',len(q), flush=True)
        count['search capped'] += 1
        return
    nonzero = span(q)[1:]
    # Every trilinear logical witness uses at most three normalizers.
    for x in nonzero:
        rx = [a & x for a in s]
        for y in nonzero:
            if any(f.parity(v & y) for v in rx):
                continue
            for z in orth(constraints + rx + [a & y for a in s], n):
                if f.parity(x & y & z):
                    print(label,'FOUND', n, list(map(f.support,s)),list(map(f.support,[x,y,z])), flush=True)
                    count['found'] += 1
                    return
    count['all compatible extensions have vanishing trilinear form'] += 1

def main():
    raw = Path(__file__).with_name('wjs_frontier.json').read_bytes()
    if hashlib.sha256(raw).hexdigest() != "2a6855bc82ff67c5c7f5d9730abf9d32ea1a28ee1f126a627e5d85d0bafa670f":
        raise ValueError("Published catalogue checksum mismatch")
    data = json.loads(raw)
    count = Counter()
    for p in data['protocols']:
        s = [int(row,2) for row in p['generator_matrix_rows'][p['k']:]]
        small = f.independent(x for x in span(s) if x.bit_count() <= 12)
        analyze(p['index'],small,p['n'],count)
    print('WJS weight-at-most-12 spans', dict(count))
    assert count == {'distance alone forces V = S': 71,
                     'trilinear form zero over all possible normalizers': 3}
    count = Counter()
    for a,b in itertools.combinations_with_replacement((4,6),2):
        for sa, sb in [(0,0), (a//2,b//2)]:
            orbits = sorted({min((i,j),((i+sa)%a,(j+sb)%b)) for i in range(a) for j in range(b)})
            def support(pred):
                return sum(1<<k for k,(i,j) in enumerate(orbits) if pred(i,j))
            s = []
            for i in range(a):
                s.append(support(lambda x,y: x in {i,(i-1)%a,(i+sa)%a,(i+sa-1)%a}))
            for j in range(b):
                s.append(support(lambda x,y: y in {j,(j-1)%b,(j+sb)%b,(j+sb-1)%b}))
            s = f.independent(s)
            assert max(x.bit_count() for x in s)<=12
            if any(f.parity(x&y&z) for x,y,z in itertools.combinations_with_replacement(s,3)):
                count['failed triorthogonal stabilizer test'] += 1
            else:
                analyze((a,b,sa,sb),s,len(orbits),count)
    print('Cyclic-join tests',dict(count))
    assert count == {'distance alone forces V = S': 3,
                     'trilinear form zero over all possible normalizers': 3}

if __name__ == '__main__':
    main()
