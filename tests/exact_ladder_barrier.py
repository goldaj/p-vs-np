"""Finite check of the ladder thresholds, separate from the proof."""
from collections import deque
from itertools import combinations

def check(m, cap, fixed):
    n=2*m
    edges=[(i,m+(i+d)%m) for i in range(m) for d in range(3)]
    def cut(s):
        return sum(((s>>u)^(s>>v))&1 for u,v in edges)
    todo=deque([0]);seen={0}
    while todo:
        s=todo.popleft()
        if s==(1<<n)-1:
            return True
        if fixed:
            # Base cover selects all left vertices.
            selected=s^((1<<m)-1)
            neighbors=(s^(1<<i)^(1<<j) for i,j in combinations(range(n),2)
                       if ((selected>>i)^(selected>>j))&1)
        else:
            neighbors=(s^(1<<i) for i in range(n))
        for t in neighbors:
            if t not in seen and cut(t)<=cap:
                todo.append(t)
                seen.add(t)
    return False

if __name__=="__main__":
    for m in (6,8,10):
        assert not check(m,4,False) and check(m,5,False)
        assert not check(m,3,True) and check(m,4,True)
        print(f"m={m}: exact finite thresholds 5 (flip), 4 (exchange)")
