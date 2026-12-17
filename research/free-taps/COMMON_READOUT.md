# Free taps with one common scalar readout

**Scope:** an exact result for the common-readout, common-transfer specialization. It does not settle [the general OpenGoat task](https://opengoat.com/c/pnp/t/693862086cdc), where the relevant normalized functionals and transfers can vary. The argument is not formalized in Lean and was not submitted.

For selected ordered rows, define a path sum with free input $c_i$ in a two-dimensional rational space, free $M_{ij}$ for $i<j$, common base vector $b$, and one fixed scalar functional $f$. Every path on one or more increasing selected rows contributes its initial input followed by the corresponding taps. Write $w_{ij}=M_{ij}c_i$. The pair output adds $w_{ij}$ to $b+c_i+c_j$. The triple adds all three pair contributions and $M_{jk}w_{ij}$ to the base plus inputs. Require pure subsets of size $s$ to score $2^{-s}$ under $f$, and mixed pairs and triples to score zero.

**Claim.** For three consecutive monochromatic blocks of $k$ rows, the first infeasible $k$ in this specialization is exactly 3. Inputs may vary arbitrarily in the obstruction.

## Five-row obstruction

Empty and single rows force $f(b)=1$ and $f(c_i)=-1/2$. Pure pairs force $f(w_{ij})=1/4$ and mixed pairs force $f(w_{ij})=0$. Choose $u<i<j<v<t$, with $i,j,v$ in the middle colour, $u$ in the first colour and $t$ in the last.

- The mixed triple $u,j,v$ has precisely one pure pair. Its chain term must satisfy $f(M_{jv}w_{uj})=1/4$. The pair $u,j$ puts $w_{uj}$ in $\ker f$.
- The pure triple $i,j,v$ forces $f(M_{jv}w_{ij})=-1/8=(-1/2)f(w_{jv})$. Thus $w_{ij}+c_j/2$ lies in $\ker f$ and is also annihilated by $fM_{jv}$. The first bullet says that $fM_{jv}$ is nonzero on the one-dimensional $\ker f$, so $w_{ij}=-c_j/2$ as a vector.
- The mixed triple $i,j,t$ again has one pure pair and requires $f(M_{jt}w_{ij})=1/4$. But the previous bullet makes this $-f(w_{jt})/2=0$, since $j,t$ is a mixed pair.

All pure or mixed pair constraints used here are explicitly those needed for the score of these three triples, along with empty and singleton calibration. No fourth-order relations are invoked.

## Witness for one or two rows per block

Choose coordinates $e=(1,0)$ and $h=(0,1)$, $c_i=e$, $f(x,y)=-x/2$ and $b=(-2,0)$. For a same-colour pair choose the matrix with columns $(-1/2,1/2)$ and $(-1/2,0)$. For a mixed pair choose columns $(0,1)$ and $(-1,0)$. Hence the two pair scores are $1/4$ and 0 as required.

In a mixed triple, if $i,j$ are the matching colour pair the chain score is $1/4$; if $j,k$ are the matching pair it is also $1/4$. If all three colours differ, the chain score is $1/2$. The remaining matching pattern (first and last have the same colour, but the middle differs) cannot arise with consecutive blocks. These exhaust all triples because no block has three rows. There are no larger pure subsets at these sizes. Exact replay of the recurrence on every constrained subset checked 8 subsets for $k=1$ and 42 for $k=2$; all coordinates and scores in this replay are dyadic of small size (represented exactly).

```python
from fractions import Fraction as Q
from itertools import combinations
for k in (1, 2):
    colour = lambda i: i//k
    count = 0
    for s in range(4):
        for S in combinations(range(3*k), s):
            R = {}
            for j in S:
                a, b = Q(1), Q(0)
                for i, (x, y) in R.items():
                    p, q = (-(x+y)/2, x/2) if colour(i)==colour(j) else (-y,x)
                    a, b = a+p,b+q
                R[j] = a,b
            got = 1 - sum(x for x,_ in R.values())/2 if R else Q(1)
            want = Q(1,2**s) if len({colour(i) for i in S})<=1 else Q(0)
            assert got==want
            count += 1
    assert count == (8 if k==1 else 42)
```
