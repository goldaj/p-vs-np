# Occurrence-bounded minimum width-two pins

The [minimum characterization](WIDTH_TWO_MINIMUM_COUNT.md) uses n directed implications and one forbidden positive pattern on a fixed pair. Its two distinguished endpoints are on the sole directed cycle. This note counts the minimum gadgets when every variable occurs in at most D clauses, and has no implication for width three or four. Counts are for a fixed labelled forbidden pair.

## Enumeration at every cap D≥3

Occurrence count is one outgoing implication plus the in-degree, plus one at either distinguished pin. A noncycle vertex can have D−1 unordered children, an ordinary cycle vertex D−2 attached noncycle trees, and a distinguished cycle vertex D−3. Write E_j(t)=sum from i=0 to j of t^i/i!. Let T be the labeled noncycle tree series: T=z E_(D−1)(T). Ordinary cycle vertices contribute B=z E_(D−2)(T). Starting the cycle at one distinguished vertex, the other cuts the ordinary vertices into two ordered strings. The pinned vertices themselves are fixed labels, not counted by z, but each can carry its allowable unordered attached trees. The resulting exponential generating function is
`G(z) = E_(D−3)(T)^2 / (1−B)^2`.
Multiply coefficient n−2 by (n−2)! for the fixed-pair count. Cap two is impossible at this size by the total occurrences 2n+2 (and adding more clauses cannot help); all caps at least three attain n+1 via the full directed cycle.

At D=3, T=z(1+T+T²/2) gives B=1−sqrt(1−2z−z²), and G=1/(1−2z−z²). Thus the count is **(n−2)! times Pell(n−1)**, with Pell(0)=0, Pell(1)=1 and recurrence P_j=2P_(j−1)+P_(j−2). Direct enumeration of functional graphs for n=2 through 7 gave 1,2,10,72,696,8400.

For cap three, mark a degree-one variable by u; it is exactly a leaf among the noncycle vertices. Replace the tree equation by T=z(u+T+T²/2). Then G=[(1−z)^2−2uz²]^(−1), so with j degree-one variables the fixed-pair count is **(n−2)! 2^j binom(n−1,2j+1)**. Equivalently, 2j+1 under uniform sampling of such gadgets is a binomial with n−1 draws and success parameter √2/(1+√2), conditioned to be odd.

## Asymptotic count and cycle length

Let φ=E_(D−1), choose τ with τφ'(τ)=φ(τ), and put ρ=τ/φ(τ). The equation has a unique positive τ since the derivative of τφ'(τ)−φ(τ) is τφ''(τ)>0 and the expression crosses zero. The tree equation gives a square-root singularity
`T = τ − γ sqrt(1−z/ρ) + O(1−z/ρ)`, with γ=sqrt(2φ(τ)/φ''(τ)).
The ordinary cycle denominator satisfies `1−B ~ c sqrt(1−z/ρ)`, with c=ρφ''(τ)γ. There are no other dominant singularities: the tree coefficients are positive at each size, including 1 and 2, so the triangle inequality for T and then for zφ'(T) is strict off the positive real point of its circle. The implicit derivative does not vanish there. The fixed-pair count is therefore asymptotic to
`E_(D−3)(τ)^2 / c^2 * (n−2)! * ρ^(−(n−2))`.

Marking ordinary cycle vertices by u changes the denominator to (1−uB)^2. The j-th derivative at u=1 is (j+1)! B^j/(1−B)^(j+2), times the unchanged pin factor. Singularity transfer and the ratio to the unmarked coefficient give scaled factorial moments (j+1)!/[c^j Γ(1+j/2)]. These are the moments of the Maxwell distribution with scale √2/c. Its finite moment generating function near zero makes it moment-determinate, so the total cycle length divided by √n tends to that law. For no occurrence cap, replace the truncated exponentials with exp and recover τ=1, ρ=e^(-1), c=√2 and the unrestricted law.

Written combinatorial and asymptotic arguments, not Lean-certified or submitted to OpenGoat.
