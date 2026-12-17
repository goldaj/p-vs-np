# The missing local defect at 858 agreements

This supplements the [rounded star construction](DEGREE_PROFILE_858.md). It distinguishes the full truncated pair bound from the rounded linear inequality in the submitted partial finding. It does not settle whether a graph obeying all the full bounds exists.

For an integer codegree t≥0 define f(t)=max(choose(t,2)−1,0) and g(t)=f(t)−(2t−4). The values of g at 0,1,2,3 are 4,2,0,0; for t≥4, g(t)=(t−2)(t−3)/2. Thus g is nonnegative, with zeros exactly at 2 and 3. The exact local inequality is

    2 W_v + sum_{u != v} g(t_uv) ≤ 251 + choose(d_v,2).

Here 251 = 4·63−1. If D_X denotes the unordered sum of g over all pairs on shore X, the full two-sided hypothesis requires

    2 D_X ≤ 74 + alpha_X − 4 alpha_Y
    2 (D_X + D_Y) ≤ 148 − 3(alpha_X + alpha_Y).

This follows by summing the local inequalities and substituting the exact moments C_X=5330+alpha_X and sum_X W=2 C_Y. In particular at most 74 unordered pairs across both shores can have codegree outside {2,3}; more tightly, half the last right-hand side is a weighted budget, with codegree 0 charged four and codegree 1 charged two. The rounded linear bounds are independently still necessary. In particular alpha_X≤18 from the two-sided rounded argument. Combining gives D_X≤46 and therefore t≤12 for each pair (g(13)=55). This upper bound and the weighted budget are necessary, not sufficient.

## Explicit scope check

The graph in `weak_graph_models.js` meets the rounded budgets, but **violates the full truncated bound at all 128 vertices**. Both shores have the same unordered codegree histogram:

| Codegree | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Unordered pairs, each shore | 394 | 380 | 401 | 191 | 326 | 73 | 115 | 0 | 75 | 34 | 13 | 1 | 0 | 13 |

The exact defect sum is 6525 per shore; the largest local excess in the truncated bound is 282. The separately constructed symmetric abstract codegree table has zero defect but does not come from this graph. Thus the remaining question is joint realization with the weighted budget and incidence constraints, not just existence of a numerical 2/3 table.

The derivation is algebraic; the witness histogram is an exact integer check and is not reported as Lean verification or an OpenGoat verdict.
