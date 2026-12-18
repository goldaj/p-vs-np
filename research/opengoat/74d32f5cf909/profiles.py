from collections import Counter
from itertools import combinations_with_replacement
A=(40,42,44,45,48,49,50)
P=[r for r in combinations_with_replacement(A,11) if sum(r)==532]
H=Counter(p.count(50) for p in P)
assert [H[k] for k in range(10)]==[4,5,7,7,7,8,7,6,4,1]
assert [p for p in P if p.count(50)==9]==[(40,42)+(50,)*9]
print(len(P), len(P)-H[7], sorted(H.items()))
