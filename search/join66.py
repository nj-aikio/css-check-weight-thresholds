from lib import *
def join(a, b):
    tets = [(('a', i), ('a', (i+1) % a), ('b', j), ('b', (j+1) % b)) for i in range(a) for j in range(b)]
    n = len(tets)
    verts = [('a', i) for i in range(a)] + [('b', j) for j in range(b)]
    S = [vec([t for t, T in enumerate(tets) if v in T]) for v in verts]
    edges = set()
    for T in tets:
        for p, q in itertools.combinations(T, 2): edges.add(frozenset((p, q)))
    Z = [vec([t for t, T in enumerate(tets) if e <= set(T)]) for e in edges]
    sign = [1 if (i + j) % 2 == 0 else 7 for i in range(a) for j in range(b)]
    return n, S, Z, sign
if __name__ == "__main__":
 for a, b in [(4,4),(4,6),(6,6)]:
    n, S, Z, e = join(a, b)
    if 0: print((a,b), 'n', n, 'rank S', V.rank(S), 'rank Zfaces', V.rank(Z), 'k_color', n - V.rank(S) - V.rank(Z),
          'wX', {wt(s) for s in S}, 'G_ok', G_ok(S, e, n)[0], 'short dual dim', len(short_dual(S, n)))
