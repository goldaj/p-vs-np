from itertools import product

def graphs(a,b):
    for bits in product((0,1), repeat=a*b):
        G=[bits[i*b:(i+1)*b] for i in range(a)]
        if not all(map(sum,G)) or not all(map(sum,zip(*G))):
            continue
        if any(sum(x*y for x,y in zip(G[i],G[j]))>1
               for i in range(a) for j in range(i+1,a)):
            continue
        yield G

def test(a,b,G):
    K=a+b+2
    e=sum(map(sum,G))
    def le(i,j):
        return i==j or i==0 or j==K-1 or (
             1<=i<=a and a<j<K-1 and G[i-1][j-a-1])
    M=[[0]*K for _ in range(K)]
    for i in range(K-1,-1,-1):
        for j in range(i,K):
            if le(i,j):
                M[i][j]=(1 if i==j else
                    -sum(M[i][k] for k in range(i,j) if le(k,j)))
    R=max(sum(abs(sum(x*y for x,y in zip(row,bits))) for row in M)
          for bits in product((-1,1),repeat=K))
    assert R==4*e+3,(a,b,G,R)
    return 1

total=sum(test(a,b,G) for a,b in product(range(1,4),repeat=2) for G in graphs(a,b))
assert total==185
print(total)
