"""Verify the integer witnesses for all nonexceptional suites of cost <= 11.

Each test word checks all three outputs. R, G and B are colours. A single
underscore denotes a blank. The empty test is included at no cost.
Run without -O. No third-party packages or data downloads are needed.
"""
from functools import lru_cache
from itertools import permutations, product
from pathlib import Path
from collections import Counter

ALPHABET = 'RGB_'
COLOURS = ALPHABET[:3]
BUDGET = 11


def play(moves, word):
    x = 0
    for ch in word:
        a, b = moves[ch]
        x = a*x + b
    return x


def cross(a, b):
    x, y, z = a
    u, v, w = b
    return (y*w-z*v, z*u-x*w, x*v-y*u)


def dot(a, b):
    return sum(x*y for x,y in zip(a,b))


def coordinates(x, y, u, v):
    return (x-u, y-v, (x-u)*(y-v))


class Model:
    def __init__(self, left, right, u, v, lengths):
        self.left = dict(zip(ALPHABET,left))
        self.right = dict(zip(ALPHABET,right))
        self.u, self.v = u, v
        basis = [self.point(c*k) for c,k in zip(COLOURS,lengths)]
        self.forms = [cross(basis[(i+1)%3],basis[(i+2)%3]) for i in range(3)]
        assert dot(self.forms[0],basis[0]) != 0
        assert self.pattern('') == (True,True,True)

    def point(self, word):
        x = play(self.left,word)
        y = play(self.right,reversed(word))
        return coordinates(x,y,self.u,self.v)

    def pattern(self, word):
        p = self.point(word)
        return tuple(dot(f,p) != 0 for f in self.forms)

    def rejects(self, word):
        # The forms are independent and vanish together at (u,v).
        return play(self.left,word) == self.u and play(self.right,reversed(word)) == self.v


def read_models():
    data = Path(__file__).with_name('catalog.txt').read_text(encoding='ascii')
    seeds = set()
    for line in data.splitlines():
        z = tuple(map(int,line.split()))
        assert len(z) == 21 and min(z[18:]) >= 1
        L = list(zip(z[:8:2],z[1:8:2]))
        R = list(zip(z[8:16:2],z[9:16:2]))
        for p in permutations(range(3)):
            # Expand the witness set only. No test cases are quotiented out.
            a,b = (tuple(M[i] for i in (*p,3)) for M in (L,R))
            ks = tuple(z[18+i] for i in p)
            seeds.add((a,b,z[16],z[17],ks))
            seeds.add((b,a,z[17],z[16],ks))
    return [Model(*s) for s in sorted(seeds)]


def expected_failures():
    # The impossibility of each pattern is proved separately in SevenTests.lean.
    for a,b,c in permutations(COLOURS):
        for extra in ((a+b,a+c,b+a,c+a), (a+b,a+c,b+a,b+c),
                      (b+a,c+a,a+b,c+b), (a+b,a+c,b+c,b+b)):
            yield frozenset((a,b,c,*extra))


def independent_counts():
    """Generating function for labelled positive-cost suites."""
    from math import comb

    def times(a,b):
        return [sum(a[i]*b[j-i] for i in range(j+1)) for j in range(BUDGET+1)]

    one = [1] + [0]*BUDGET
    mono = negative = one
    for k in range(1,BUDGET+1):
        m = 3**k + k*3**(k-1) - 3
        mono = times(mono,[int(i in (0,k)) for i in range(BUDGET+1)])
        negative = times(negative,[comb(m,i//k) if i%k==0 else 0
                                  for i in range(BUDGET+1)])
    mono[0] = 0
    return times(negative,times(mono,times(mono,mono)))


def check():
    models = read_models()
    all_bits = (1 << len(models)) - 1
    print('Models including symmetries:',len(models))

    @lru_cache(None)
    def mask(word):
        if len(set(word)) == 1 and word[0] != '_':
            want = tuple(c == word[0] for c in COLOURS)
            return sum(1 << i for i,m in enumerate(models) if m.pattern(word) == want)
        return sum(1 << i for i,m in enumerate(models) if m.rejects(word))

    def monocolour(c, start, left, ws, bits):
        # Increasing lengths enumerate subsets for one colour. Move on only
        # after choosing at least one test of the current colour.
        if c == 3:
            yield ws,bits
            return
        for n in range(start,left-(2-c)+1):
            w = COLOURS[c]*n
            available = bits & mask(w)
            yield from monocolour(c+1,1,left-n,ws+(w,),available)
            yield from monocolour(c,n+1,left-n,ws+(w,),available)

    live = {k:list(monocolour(0,1,k,(),all_bits)) for k in range(3,BUDGET+1)}

    # At least three units of cost are needed for the live tests.
    bad = []
    for k in range(1,BUDGET-2):
        for s in product(ALPHABET,repeat=k):
            if s.count('_') <= 1 and ('_' in s or len(set(s)) > 1):
                bad.append(''.join(s))

    def rejected(start, left, ws, bits):
        yield ws,left,bits
        for i in range(start,len(bad)):
            w = bad[i]
            if len(w) > left-3:
                break
            yield from rejected(i+1,left-len(w),ws+(w,),bits & mask(w))

    totals = Counter()
    misses = set()
    for neg,left,nmask in rejected(0,BUDGET,(),all_bits):
        for pos,pmask in live[left]:
            suite = pos+neg
            cost = BUDGET-left+sum(map(len,pos))
            totals[cost] += 1
            if (nmask & pmask) == 0:
                assert len(suite) == len(set(suite))
                misses.add(frozenset(suite))
    print('All labelled suites using each colour, by cost:',dict(sorted(totals.items())))
    assert [totals[k] for k in range(BUDGET+1)] == independent_counts()
    print('Total:',sum(totals.values()))
    print('Uncovered by catalogue:',len(misses))
    expected = set(expected_failures())
    assert len(expected) == 15
    assert misses == expected, (len(misses-expected),len(expected-misses))
    assert all(sum(map(len,s)) == BUDGET for s in misses)

    # A transitive triangle with its middle double works without the empty word.
    # Its three scores are (1+x)y, (1+x)(1+y), x(1+y).
    for w in ('R','G','B','GG','RG','RB','GB'):
        x = play({'R':(0,1),'G':(-1,0),'B':(0,-1)},w)
        y = play({'R':(0,-1),'G':(-1,0),'B':(0,1)},reversed(w))
        outputs = ((1+x)*y,(1+x)*(1+y),x*(1+y))
        assert tuple(t != 0 for t in outputs) == tuple(set(w)=={c} for c in COLOURS)
    print('Every uncovered suite is one of the predicted patterns.')


if __name__ == '__main__':
    check()
