"""Recognize complete 3-XOR blocks; verify on K4 and adversarial sign edits."""
from collections import defaultdict
from itertools import combinations, product

def banned(charge):
    return {i for i in range(8) if i.bit_count() % 2 != charge}

def recognize(formula):
    blocks = defaultdict(set)
    for clause in formula:
        lit = sorted(clause, key=abs)
        key = tuple(map(abs, lit))
        if len(key) != 3 or len(set(key)) != 3 or 0 in key:
            return None
        blocks[key].add(sum(int(x < 0) << i for i, x in enumerate(lit)))
    choices = {frozenset(banned(c)): c for c in (0, 1)}
    if any(frozenset(v) not in choices for v in blocks.values()):
        return None
    return {k: choices[frozenset(v)] for k, v in blocks.items()}

def clause(key,m):
    return tuple(-x if m >> j & 1 else x for j, x in enumerate(key))

def check():
    edges = list(combinations(range(4), 2))
    triples = [tuple(i + 1 for i, e in enumerate(edges) if v in e) for v in range(4)]
    rejected = 0
    for charges in product(range(2),repeat=4):
        ts = dict(zip(triples,charges))
        f = [clause(t,m) for t, charge in ts.items() for m in sorted(banned(charge))]
        assert recognize(f[::-1]) == ts
        for assignment in range(64):
            sat = all(any(bool(assignment >> (abs(l)-1) & 1) != (l < 0) for l in c) for c in f)
            affine = all(sum(assignment >> (v-1) & 1 for v in t)%2 == p for t,p in ts.items())
            assert sat == affine
        assert any(all(sum(a >> (v-1) & 1 for v in t)%2 == p for t,p in ts.items()) for a in range(64)) == (sum(charges)%2==0)
        for i,c in enumerate(f):
            t = tuple(map(abs,c))
            for m in range(8):
                if m in banned(ts[t]): continue
                g=f.copy();g[i]=clause(t,m)
                assert recognize(g) is None
                rejected+=1
    assert rejected==1024
    print("16 charge patterns × 64 assignments; 1,024 single-clause replacements rejected")

if __name__=="__main__":
    check()
