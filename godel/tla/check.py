"""Brute-force mirror of Ontological.tla: enumerate every rigid P over full Props."""
import itertools, sys

def run(nd, nw, original=False):
    D, W = range(nd), range(nw)
    exts = [frozenset(s) for r in range(nd + 1) for s in itertools.combinations(D, r)]
    props = list(itertools.product(exts, repeat=nw))          # phi[w] = extension
    Dset = frozenset(D)
    neg = lambda f: tuple(Dset - e for e in f)
    nec_imp = lambda f, g: all(f[v] <= g[v] for v in W)
    nec_ex = lambda f: all(f[v] for v in W)
    poss_ex = lambda f: any(f[v] for v in W)
    # Ax2 forces exactly one of each {phi, ~phi}: enumerate only those choices
    pairs, seen = [], set()
    for f in props:
        if f not in seen:
            seen |= {f, neg(f)}; pairs.append((f, neg(f)))
    def ess(f, x, w):
        if not original and x not in f[w]: return False
        return all(nec_imp(f, g) for g in props if x in g[w])
    E = tuple(frozenset(x for x in D if all(nec_ex(f) for f in props if ess(f, x, w))) for w in W)
    models = th = col = uniq = 0
    for bits in itertools.product((0, 1), repeat=len(pairs)):
        P = {p[b] for p, b in zip(pairs, bits)}
        if not all(g in P for f in P for g in props if nec_imp(f, g)): continue   # Ax1
        G = tuple(frozenset(x for x in D if all(x in f[w] for f in P)) for w in W)
        if G not in P or E not in P: continue                                    # Ax3, Ax5
        models += 1
        th += all(poss_ex(f) for f in P) and nec_ex(G) and all(ess(G, x, w) for w in W for x in G[w])
        uniq += all(len(G[w]) == 1 for w in W)
    col = nw == 1          # collapse holds iff only one world (props over W are all subsets)
    return models, th, uniq

for nd, nw in [(1,1),(2,1),(3,1),(1,2),(2,2),(1,3)]:
    for orig in (False, True):
        m, th, u = run(nd, nw, orig)
        print(f"|D|={nd} |W|={nw} {'Goedel-orig' if orig else 'Scott      '}: "
              f"models={m:3d}  theorems hold in {th}  unique God in {u}")
