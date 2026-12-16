"""Independent finite tests for indexed.py. Run with Python 3, assertions on."""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from pathlib import Path
from random import Random
import subprocess
import sys

from indexed import fan, formula, grid, layout, vertex


def names(clause):
    return frozenset(map(abs, clause))


def act(cnf, table):
    return {frozenset(table[abs(x)] * (1 if x > 0 else -1) for x in c)
            for c in cnf}


def restrict(cnf, fixed):
    return {c.difference(-x for x in fixed) for c in cnf if c.isdisjoint(fixed)}


def satisfy(cnf):
    """Return one partial model, or None. Only used on the exterior."""
    if not cnf:
        return set()
    clause = min(cnf, key=len)
    for x in clause:
        rest = satisfy(restrict(cnf, {x}))
        if rest is not None:
            return rest | {x}
    return None


def simplify(cnf):
    while True:
        units = {next(iter(c)) for c in cnf if len(c) == 1}
        lits = set().union(*cnf)
        pures = {x for x in lits if -x not in lits}
        if units or pures:
            assert not any(-x in units for x in units)
            cnf = restrict(cnf, units | pures)
            continue
        binary = {c for c in cnf if len(c) == 2}
        return {c for c in cnf if not any(d < c for d in binary)}


def test_small_blocks():
    total = 0
    for ell in (1, 2):
        vs = tuple(range(1, 4+2*ell))
        blocks = [set(fan(vs,i)) for i in range(2**ell)]
        for idx, cnf in enumerate(blocks):
            solutions = [s for s in product((1,-1), repeat=len(vs))
                         if not restrict(cnf, {x*k for x,k in zip(vs,s)})]
            assert set(solutions) == {(1,)*len(vs), (-1,)*len(vs)}
        # A map takes a constant model to a constant model.
        # Hence every admissible sign vector occurs in this loop.
        for idx, cnf in enumerate(blocks):
            target = {frozenset(cb): j for j,cb in enumerate(blocks)}
            hits = []
            for p in permutations(vs):
                for sign in (-1,1):
                    table = {x:sign*y for x,y in zip(vs,p)}
                    j = target.get(frozenset(act(cnf,table)))
                    if j is not None:
                        hits.append((j,p,sign))
                    total += 1
            assert hits == [(idx,vs,1)]
    print("Signed maps after constant-model filter:", total)


def decode(cnf, ell):
    """Recover every complete fan directly from anonymous signed clauses."""
    m = 2+2*ell
    triples = defaultdict(set)
    for c in cnf:
        if len(c) == 3:
            triples[names(c)].add(c)
    groups = {t for t,cs in triples.items() if len(cs) == 6}
    blocks = {}
    while groups:
        family = {groups.pop()}
        while True:
            joint = frozenset().union(*family)
            add = {t for t in groups if not t.isdisjoint(joint)}
            if not add:
                break
            family.update(add)
            groups.difference_update(add)
        if len(family) != m-1:
            continue
        h, = frozenset.intersection(*family)
        chains = defaultdict(set)
        for t in family:
            x,y = t-{h}
            chains[x].add(y)
            chains[y].add(x)
        ends = {x for x in chains if len(chains[x]) == 1}
        anchor = triples[frozenset(ends | {h})]
        if len(anchor) != 1:
            continue
        extra, = anchor
        hub, = (x for x in extra if abs(x) == h)
        pos = {h:hub}
        for t in family:
            a,b = t-{h}
            good, = ((x,y) for x,y in product((a,-a),(b,-b))
                     if not restrict(triples[t],{hub,x,y}))
            for v,w in [(a,good[0]),(b,good[1])]:
                assert pos.setdefault(v,w) == w
        first, = (x for x in ends if pos[x] in extra)
        line = [first]
        while True:
            more = chains[line[-1]] - set(line)
            if not more:
                break
            x, = more
            line.append(x)
        order = (hub,) + tuple(pos[x] for x in line)
        assert len(order) == m+1 and -order[-1] in extra
        digits = []
        for j in range(ell):
            match = [u for u in (0,1)
                     if frozenset((order[1],order[2+2*j+u],-order[m])) in cnf]
            if len(match) != 1:
                break
            digits.append(match[0])
        if len(digits) == ell:
            index = sum(u<<j for j,u in enumerate(digits))
            assert index not in blocks
            assert set(fan(order,index)) <= cnf
            blocks[index] = order
    return blocks


def connected(a,b,es):
    seen = {a}
    while True:
        enlarged = seen | {v for e in es if seen.intersection(e) for v in e}
        if enlarged == seen:
            return b in seen
        seen = enlarged


def cyclic(es):
    return {e for e in es if connected(*e, es-{e})}


def port(v, e, xs):
    return xs[1] if v == e[0] else xs[-1]


def test_hidden_cores():
    rng = Random(8173)
    graph = list(combinations(range(4),2))
    names_by_edge = layout(graph)
    cnf = set(formula(graph,{0}))
    keep = {e for e in graph if 0 not in e}
    nvar = sum(map(len,names_by_edge.values()))
    expected = {c for c in cnf if any(names(c) <= set(names_by_edge[e]) for e in keep)}
    count = Counter()
    for a,b in product((0,1), repeat=2):
        outside = {1:a,2:b,3:1^a^b}
        core = expected.copy()
        for v in (1,2,3):
            core.update(vertex([port(v,e,names_by_edge[e]) for e in keep if v in e],
                               outside[v]))
        for x,y in product(names_by_edge[0,1],names_by_edge[0,2]):
            residual = restrict(cnf, {x if a else -x, y if b else -y})
            for flag,rc in (("raw",residual),("simplified",simplify(residual))):
                table = {i+1:u*rng.choice((-1,1)) for i,u in
                         enumerate(rng.sample(range(1,nvar+1),nvar))}
                hidden = act(rc,table)
                recovered = decode(hidden,3)
                found = cyclic({graph[i] for i in recovered})
                assert found == keep
                inverse = {}
                for e in found:
                    for p,q in zip(names_by_edge[e],recovered[graph.index(e)]):
                        assert table[p] == q
                        inverse[abs(q)] = p if q>0 else -p
                zero = {c for c in hidden if names(c).isdisjoint(inverse)}
                model = satisfy(zero)
                assert model is not None
                boundary = {x for c in hidden - zero for x in names(c) if x not in inverse}
                fixed = {table[names_by_edge[0,v][-1]] * (1 if bit else -1)
                         for v,bit in outside.items()}
                assert boundary <= names(fixed)
                if flag == "raw":
                    assert boundary == names(fixed) - {abs(table[x]), abs(table[y])}
                for u in boundary:
                    k = u if u in fixed else -u
                    assert k in model and satisfy(restrict(zero,{-k})) is None
                assert act(restrict(hidden,model),inverse) == core
                count[flag] += 1
    print("Signed K4 histories with exact cores:", dict(count))


def test_diamond():
    old = set(combinations(range(4),2)) - {(0,1)}
    old.update({(0,4),(1,5),(4,5)})
    exterior = [(4,6),(5,7),(6,8),(6,9),(7,8),(7,9),(8,9)]
    graph = old | set(exterior)
    assert cyclic(graph) == graph
    assert cyclic(graph - {exterior[0]}) == graph - set(exterior[:2])
    assert cyclic(old) == old and all(connected(0,x,old) for x in range(6))
    counts = Counter()
    for xs in product((0,1),repeat=len(exterior)):
        if all(sum(x for e,x in zip(exterior,xs) if v in e)%2 == 0
               for v in (6,7,8,9)):
            counts[xs[:2]] += 1
    assert counts == {(0,0):4,(1,1):4}
    assert (1<<(len(graph)-10+1)) == sum(counts.values())*(1<<(len(old)-6+1))
    print("Diamond multiplicities by boundary labels:", dict(counts))


def test_tori():
    for t in range(3,9):
        graph = grid(t)
        assert Counter(v for e in graph for v in e) == {x:3 for x in range(4*t*t)}
        assert len(graph) == len(set(graph)) == 6*t*t
        for row in (True,False):
            for k in range(t):
                cells = {x for x in range(4*t*t)
                         if (x//(4*t) if row else (x//4)%t) == k}
                line = {e for e in graph if set(e) <= cells}
                assert len(line) == 5*t and cyclic(line) == line
                assert all(connected(min(cells),v,line) for v in cells)
    script = str(Path(__file__).with_name("indexed.py"))
    out = subprocess.check_output([sys.executable,"-B",script,"3"],text=True).splitlines()
    assert out[0] == "p cnf 810 4734", out[0]
    clauses = set()
    for line in out[1:]:
        *c,last = map(int,line.split())
        assert last == 0 and len(c) == len(names(c)) == 3 and 1 <= min(names(c))
        assert max(names(c)) <= 810
        clauses.add(frozenset(c))
    assert len(clauses) == len(out)-1 == 4734
    assert clauses == set(formula(grid(3),{0}))
    assert len(decode(clauses,6)) == 54
    print("Expanded torus sides 3 through 8. First instance:", out[0])


if __name__ == "__main__":
    test_small_blocks()
    test_hidden_cores()
    test_diamond()
    test_tori()
