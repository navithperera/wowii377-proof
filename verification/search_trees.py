"""Check Conjecture 377, and the stronger bound gamma_t >= |I| + 2 outside the exceptional
family, on all non-isomorphic trees with 3..N vertices (default N = 12; the note reports N = 17).
Evidence only: the proof does not depend on this computation.

Usage: python3 search_trees.py [N]      (needs networkx)
"""
import sys
import networkx as nx

def gamma_t(T):
    """Exact total domination number of a tree by dynamic programming."""
    root = next(iter(T))
    parent = {root: None}; order = [root]
    for u in order:
        for v in T[u]:
            if v not in parent:
                parent[v] = u; order.append(v)
    INF = 10**9
    f = {}  # f[u][(s, d)]: u in D (s), u dominated by a child (d); subtree except u dominated
    for u in reversed(order):
        children = [v for v in T[u] if v != parent[u]]
        res = {}
        for s in (0, 1):
            best = {0: 0, 1: INF}
            for c in children:
                nb = {0: INF, 1: INF}
                for k, val in best.items():
                    if val >= INF: continue
                    for sc in (0, 1):
                        for dc in (0, 1):
                            v = f[c][(sc, dc)]
                            if v >= INF or (dc == 0 and s == 0): continue
                            nk = k or sc
                            nb[nk] = min(nb[nk], val + v)
                best = nb
            for d in (0, 1):
                res[(s, d)] = best[d] + s if best[d] < INF else INF
        f[u] = res
    return min(f[root][(s, 1)] for s in (0, 1))

def invariants(T):
    n = T.number_of_nodes()
    deg = dict(T.degree()); Delta = max(deg.values())
    M = {v for v in T if deg[v] == Delta}
    I = [v for v in M if not any(u in M for u in T[v])]
    m = sorted(deg.values())[n // 2]
    return len(I), m

def exceptional(T):
    """z adjacent to leaves and to vertices of I, each having only z and leaves as neighbours."""
    deg = dict(T.degree()); Delta = max(deg.values())
    M = {v for v in T if deg[v] == Delta}
    I = {v for v in M if not any(u in M for u in T[v])}
    for z in T:
        if z in I: continue
        J = [w for w in T[z] if deg[w] > 1]
        if J and set(J) == I and all(deg[u] == 1 for w in J for u in T[w] if u != z):
            return True
    return False

N = int(sys.argv[1]) if len(sys.argv) > 1 else 12
total = 0
for n in range(3, N + 1):
    for T in nx.nonisomorphic_trees(n):
        total += 1
        g = gamma_t(T); i, m = invariants(T)
        assert g >= i + m, ("counterexample to 377", list(T.edges()))
        if g < i + 2:
            assert exceptional(T) and m == 1, ("stronger bound fails", list(T.edges()))
print(f"Checked {total} trees with 3..{N} vertices: no counterexample.")
