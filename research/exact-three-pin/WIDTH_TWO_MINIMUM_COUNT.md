# Counting minimum exact-width-two pinning gadgets

Normalize the unique satisfying assignment to the all-zero vector. A clause on two distinct variables is represented by the single forbidden two-bit pattern on those coordinates. For n≥2, a minimum gadget has n+1 clauses. Fix the two variable labels a,b of the all-positive forbidden pattern (the forbidden assignment is 11, regardless of how clause literals are written).

**Characterization.** Each singleton assignment must be rejected by a distinct clause forbidding (x_i,x_j)=(1,0) for some j≠i. The all-ones assignment requires a separate forbidden-11 pattern. With equality there is exactly one implication i→j per variable, no loops, and one forbidden-11 pair. Variable supports that obey all implications are forward-closed. Every nonempty forward-closed support contains a directed cycle; each cycle itself is forward-closed. Hence there is a unique allowed support (the empty one) precisely when the functional digraph has one directed cycle, containing both a and b. Every other vertex is in a rooted in-tree of this cycle. This also supplies gadgets attaining n+1.

**Exact count.** For cycle length l choose its remaining l−2 labels, then a cyclic order, giving binom(n−2,l−2)(l−1)! choices. The number of rooted forests with that fixed root set is l n^(n−l−1) (equal to one at l=n). To see it, add a distinguished vertex joined to all roots; the Prüfer code counts trees with its degree l, and symmetry divides by binom(n,l) to fix its neighbor set. Multiply to get the count for a fixed l. Put P_l=product over 2≤k<l of (1−k/n), with P_(n+1)=0. The count divided by n^(n−2) is (l−1)(P_l−P_(l+1)). Telescoping therefore gives the fixed-pair total
`(n−2)! * sum from j=0 to n−2 of n^j/j!`.
For n=2 through 6 this gives 1,4,26,236,2760. For an unspecified forbidden pair multiply by binom(n,2); the unique forbidden-11 pattern identifies the choice.

**Cycle law.** Let R be the number of iid uniform labels drawn before the first repeat, conditional on R≥2. Its survival at l is P_l, so the gadget cycle length has exactly the size-biased-by-(R−1) law of R. For l/√n tending to x, the normalized summand tends to x² exp(−x²/2). The bound P_l≤exp(−[l(l−1)/2−1]/n) controls tails for the Riemann sum. Thus the fixed-pair count is asymptotic to sqrt(pi/2) n^(n−3/2), and the rescaled length converges to density sqrt(2/pi) x² exp(−x²/2) for x>0.

Combinatorial proof, not a Lean theorem and not submitted to OpenGoat. No claim is made for width greater than two or for literature priority.
