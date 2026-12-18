"""Enumerate the checks explicitly stated in the refuted row-mask rank lemma."""
from itertools import product

def subset(a, b):
    return not (a & ~b)

N=16
valid=invalid=invalid_passing=0
for L,U,A,B in product(range(N), repeat=4):
    if not (subset(L,U) and subset(L,A) and subset(B,U)):
        continue
    for bit in (1,2,4,8):
        if not (U&bit and not L&bit and (A&bit or not B&bit)):
            continue
        rank_ok = max(0,B.bit_count()-A.bit_count())+1 <= U.bit_count()-L.bit_count()
        if subset(A,B):
            valid+=1
            assert rank_ok
            assert subset(B & ~A, (U & ~L) & ~bit)
        else:
            invalid+=1
            invalid_passing+=int(rank_ok)
assert (valid,invalid,invalid_passing)==(1000,5144,5144)
print(valid, invalid, invalid_passing)
