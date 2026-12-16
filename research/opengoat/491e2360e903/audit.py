from math import comb
from fractions import Fraction

for m in range(11, 81):
    ds = range((m+1)//2, m+1)
    faces = sum(comb(m,d)*2**(m-d) for d in ds)
    assert faces <= 3**m
    for d in ds:
        s = (2**d-2*m)//(d+5)
        assert 2 <= s and s*(d+5)+2*m <= 2**d
        assert 16*(d+1) <= 2**(d+5)
    assert Fraction(faces,2**(2*m)) <= Fraction(3,4)**m < 1
print("70 dimensions of the ambient cube (m=11..80), all integer checks passed.")
