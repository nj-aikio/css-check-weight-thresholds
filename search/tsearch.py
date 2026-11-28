from lib import *
def analyze_T(S, e, n, report=True, limit=24):
    """Find x with V = S + <x> exactly preserved by T^e, phi(x) odd. Returns list of x (coset-min) or info."""
    ok, why = G_ok(S, e, n)
    if not ok: return ('G fails', why)
    odd = vec([j for j in range(n) if e[j] % 2])
    W = short_dual(S, n)
    cons = list(W) + [(s & t & odd) for s in S for t in S]
    U = V.kernel(cons, n)
    # quotient U / S
    Q = V.complement_basis(S, U)
    if report: print('dim U', len(U), 'dim U/S', len(Q))
    if len(Q) > limit: return ('too big', len(Q))
    def ew(x): return sum(e[j] for j in sup(x, n))
    # enumerate x in span(Q) (coset reps; adding s in S keeps conditions? check)
    sols = []
    span = [0]
    for b in Q: span += [x ^ b for x in span]
    spanS = [0]
    for b in S: spanS += [x ^ b for x in spanS]
    for x in span[1:]:
        if ew(x) % 2 == 0: continue
        if any(ew(x & s) % 4 for s in S): continue
        m = min(wt(x ^ s) for s in spanS)
        sols.append((m, x))
    sols.sort(key=lambda t: -t[0])
    return sols
if __name__ == '__main__':
    from join66 import join
    for a, b in [(4,4),(4,6),(6,6)]:
        n, S, Z, e = join(a, b)
        r = analyze_T(S, e, n)
        print((a,b), r if isinstance(r, tuple) else ('solutions', len(r), 'best coset min wt', r[0][0] if r else None))
