"""An exact fixed-pair obstruction after a genuine marking step.

Only the Python standard library is needed. Counts in the final laws are
units of 1/128 per partition. Give each injective assignment of colour
names to the classes an equal share of its partition probability.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path

V = "abcdefgh"
EDGES = frozenset("ad bd be ce df dg ef ch fh gh".split())
IMAGE = dict(zip(V, "abcdebbe"))  # f,g copy b and h copies e.
BASE = {
    "abcd": ["0001", "0012", "0102", "0112"],
    "abce": ["0001", "0120"],
    "abde": ["0011", "0120"],
    "acde": ["0011", "0120"],
    "bcde": ["0012", "0122"],
}

# An exchange has three positive and three negative terms. An entry such
# as 'ae/ag/eg' specifies one partition by ALL its equal pairs.
# Each negative term is already present in the global proper distribution.
REPAIRS = {
    "abch": ("bh ah/bc ac", "bc ah ac/bh"),
    "abeh": ("ae/bh ah ab/eh", "eh ae ab/ah/bh"),
    "aceg": ("eg ae/cg ac", "cg ae ac/eg"),
    "aegh": ("ah/eg ag/eh ae", "eh ah ae/ag/eg"),
    "bcdh": ("bh/cd dh bc", "cd bh bc/dh"),
    "begh": ("bh/eg eh bg", "eg bh bg/eh"),
    "cdeg": ("cd/eg de cg", "eg cg/de cd"),
}


def subsets(s, k):
    return ["".join(z) for z in combinations(s, k)]


def marks(vertices, edges):
    adj = {x: {y for y in vertices if "".join(sorted((x, y))) in edges}
           for x in vertices}
    assert not any(adj[x] & adj[y] for x, y in edges)
    todo, seen = [vertices[0]], {vertices[0]}
    for x in todo:
        for y in adj[x]-seen:
            todo.append(y)
            seen.add(y)
    assert seen == set(vertices)
    initial = {t for t in subsets(vertices, 3)
               if any(set(t) <= adj[x] for x in vertices)}
    now = set(initial)
    while True:
        old = now.copy()
        for s in subsets(vertices, 4):
            if edges.intersection(subsets(s, 2)):
                continue
            faces = set(subsets(s, 3))
            if len(now & faces) >= 3:
                now.update(faces)
        if old == now:
            return initial, now


def code(x, s):
    return "/".join(p for p in subsets(s, 2) if x[p[0]] == x[p[1]])


def legal(x, s, edges, marked):
    if any(x[a] == x[b] for a, b in edges if a in s and b in s):
        return False
    return all(len({x[i] for i in t}) <= 2 for t in marked if set(t) <= set(s))


def restricted(s, mapping):
    """Choose one containing base bag and restrict its exact distribution."""
    use = [k for k in BASE if all(mapping[v] in k for v in s)]
    bag = min(use)
    law = Counter()
    for word in BASE[bag]:
        col = dict(zip(bag, word))
        assignment = {i: col[mapping[i]] for i in s}
        law[code(assignment, s)] += 72 // len(BASE[bag])
    assert sum(law.values()) == 72
    return law


def count(law, pair):
    return sum(k for word, k in law.items() if pair in word.split("/"))


def audit(vertices=V, edges=EDGES):
    initial, marked = marks(vertices, edges)
    if vertices == V:
        assert initial == set("abf abg afg bcf bfg cfg deh".split())
        assert marked-initial == {"bcg"}
    assert "abc" not in marked
    # Uniform global proper partitions. Distinct colour labellings of a
    # partition induce the same bag partition. Retain one representative.
    global_law = {}
    for word in product(range(3), repeat=len(vertices)):
        x = dict(zip(vertices, word))
        if all(x[a] != x[b] for a, b in edges):
            assert legal(x, vertices, edges, marked)
            global_law[code(x, vertices)] = x
    assert len(global_law) == 28
    fam, prescribed, missing = {}, {}, set()
    allowed_count, labelled_count = 0, 0
    for s in subsets(vertices, 4):
        allowed = Counter()
        for word in product(range(3), repeat=4):
            x = dict(zip(s, word))
            if legal(x, s, edges, marked):
                allowed[code(x, s)] += 1
        assert set(allowed.values()) <= {3, 6}
        allowed_count += len(allowed)
        labelled_count += sum(allowed.values())
        law = restricted(s, IMAGE)
        assert law.keys() <= allowed.keys()
        global_part = Counter(code(x, s) for x in global_law.values())
        if allowed.keys()-global_part.keys():
            missing.add(s)
        background = Counter({p: 2*k for p, k in global_part.items()})
        before = {p: count(background, p) for p in subsets(s, 2)}
        if s in REPAIRS:
            plus, minus = REPAIRS[s]
            assert allowed.keys()-global_part.keys() == {plus.split()[0]}
            background.update(plus.split())
            background.subtract(minus.split())
        assert background.keys() == allowed.keys()
        assert min(background.values()) >= 1
        assert sum(background.values()) == 56
        assert before == {p: count(background, p) for p in subsets(s, 2)}
        law.update(background)
        assert law.keys() == allowed.keys()
        assert min(law.values()) > 0 and sum(law.values()) == 128
        fam[s] = law
        for p in subsets(s, 2):
            c = count(law, p)
            assert c == prescribed.setdefault(p, c)
            assert c == 0 if p in edges else 0 < c < 128
    assert missing == REPAIRS.keys()
    assert len(fam) == 70 and len(prescribed) == 28
    assert all(v % 2 == 0 for v in prescribed.values())
    p = {k: v//2 for k, v in sorted(prescribed.items())}
    assert [p[i] for i in "ab ac bc ae cd".split()] == [32, 31, 34, 22, 2]
    print("Marks", sorted(initial), "new", sorted(marked-initial))
    print("Bags, legal partitions and legal named colourings",
          len(fam), allowed_count, labelled_count)
    print("Pair numerators over 64", p)
    print("Missing global projections repaired", len(missing))
    return fam, p


def check_bounds(p):
    for a, b, c, u in product(range(3), repeat=4):
        t = int(a == b == c)
        assert 1 + 2*t <= sum(x == y for x, y in combinations((a, b, c, u), 2))
        assert (a == u) + (a == b) + (a == c) <= 1 + t + (b == u) + (c == u)
    upper = Fraction(p["ab"]+p["ac"]+p["bc"]+p["cd"]-64, 128)
    lower = Fraction(p["ae"]+p["ab"]+p["ac"]-64, 64)
    assert upper == Fraction(35, 128) < Fraction(42, 128) == lower
    assert (lower-upper)*2/6 == Fraction(7, 384)
    print("Disjoint bounds", upper, lower, "perturbation threshold", (lower-upper)/3)



CANONICAL = (
    "0000", "0001", "0010", "0011", "0012", "0100", "0101",
    "0102", "0110", "0111", "0112", "0120", "0121", "0122",
)


def render(laws):
    lines = ["\t".join(("bag",) + CANONICAL)]
    for s, law in sorted(laws.items()):
        keys = [code(dict(zip(s, label)), s) for label in CANONICAL]
        assert len(set(keys)) == 14 and set(law) <= set(keys)
        lines.append("\t".join([s] + [str(law[k]) for k in keys]))
    return "\n".join(lines)+"\n"


if __name__ == "__main__":
    laws, data = audit()
    check_bounds(data)
    tsv = Path(__file__).with_name("laws.tsv")
    assert tsv.read_text(encoding="utf-8") == render(laws)
    print("Every integer in laws.tsv verified.")
