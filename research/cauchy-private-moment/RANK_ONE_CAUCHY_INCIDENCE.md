# Rank-one rigidity for Cauchy matrices: generic versus exceptional poles

**Status:** an analytic supplement, not a Lean theorem and not an OpenGoat submission. The finite construction below was replayed in integer arithmetic. This concerns the terminal rank-one regime, not intermediate-rank questions.

Let (A_{ij}=1/(x_i+y_j)), with distinct poles on each side and nonzero sums. Write (s(A)) for the maximum number of entries retained by a matrix of rank at most one; the number of edits required is (n^2-s(A)).

1. Over the reals, every such square matrix has (s(A)=O(n^{4/3})). For (B=uv^T), discard positions with zero row or column factor since none agree. A remaining match is exactly an incidence of point ((1/v_j,y_j)) with line (Y=X/u_i-x_i). Points are distinct by their second coordinates, lines by their intercepts. Apply [Szemerédi–Trotter, Theorem 1](https://trotter.math.gatech.edu/papers/38.pdf) to at most (n) points and lines.
2. The exponent is sharp over positive integer poles. For integer (k\ge 1) set (z=2k^2+1), let (n=2k^3), and use the column labels ((a,w)) with (1\le a\le k, 1\le w\le 2k^2). Put (y=w+za), (v=1/(a+z)). For rows ((m,b)), (1\le m\le k, 1\le b\le k^2), put (x=(m+z)z-b, u=1/(m+z)). Positivity and distinctness on each side follow from disjoint blocks of width less than (z). Matching is exactly (w=ma+b), which has one valid (w) for each (a), so the (k^3) rows give exactly (k^4) matches. Pad the remaining rows by distinct positive poles with (u=0). For arbitrary (n\ge2), choose the largest (k) with (2k^3\le n) and pad both sides, obtaining (s(A)=\Omega(n^{4/3})) for an explicit family.
3. For generic poles, in contrast, (s(A)=2n-1). On any simple cycle of the agreement graph, alternating products of the entries must be equal. Clearing reciprocals makes this equality the vanishing of the difference of two products of distinct linear forms (x_i+y_j), one product for each alternating edge set. It is not the zero polynomial: unique factorization gives different products because the edge sets are disjoint. There are finitely many simple cycles. Off the union of their zero sets the agreement graph is a forest, so has at most (2n-1) edges. Conversely, prescribe matches on the first row and first column: (u_i=A_{i1}) and (v_j=A_{1j}/A_{11}) do so for every Cauchy matrix. The generic conclusion applies on a nonempty Zariski-open set and includes rational positive choices; it is not asserted for all rational poles.

## Reproduction

The following Python code checks the family up to (k=6) without floating point (matching is cross-multiplied). It gives ((n,s_{\rm witness})=(2,1),(16,16),(54,81),(128,256),(250,625),(432,1296)). These are witness scores, not exact maxima for the corresponding pole sets.

```python
for k in range(1, 7):
    n, z = 2*k**3, 2*k*k+1
    rows = [((m+z)*z-b, m+z) for m in range(1,k+1) for b in range(1,k*k+1)]
    cols = [(w+z*a, a+z) for a in range(1,k+1) for w in range(1,2*k*k+1)]
    top = max(x for x, _ in rows)
    rows += [(top+j, 0) for j in range(1,n-len(rows)+1)]
    assert len({x for x, _ in rows}) == len({y for y, _ in cols}) == n
    assert min(x for x, _ in rows) > 0 and min(y for y, _ in cols) > 0
    count = sum(x+y == h*t for x,h in rows for y,t in cols)
    assert count == k**4
    print(n, count)
```
