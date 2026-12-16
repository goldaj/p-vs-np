# The single-toggle even correction is exactly two

[Survey](https://opengoat.com/c/pnp/t/5b6cf23b36bb) · [Verified odd-sector result](https://opengoat.com/c/pnp/t/e72dd6144d76) · [Finite reproducer](check_small.py)

Let x,y be the two Boolean vectors on the three markers plus a nonempty vertex set V. For a tested permutation p, write Sₚ={i:xᵢ≠yₚ₍ᵢ₎}. Its cardinality modulo two equals the parity of the sum of all bits of x and y, independently of p. Thus in the extended rule the odd sector is identical to the already verified one; all new solutions are even.

The tests include swap(a,a), the identity, for every choice of j. In the even sector the rule permits an empty mismatch set, or a pair containing j. A fixed pair cannot contain every j because there are at least four indices. The identity therefore gives x=y. Now under swap(a,i), if y(a) differs from y(i), the mismatch is exactly {a,i}; again choose a marker index j outside the pair, a contradiction. This forces y(i)=y(a) for every i. Conversely both constant equal pairs pass every test, since every mismatch set is empty. The clauses involving graph edges have no effect on the two added pairs.

Therefore the extended count is **4·#IndependentSet(G)+4·(|V|+2)+2**, using the checked old odd-sector theorem. The +2 term is exact for every nonempty loopless graph; it does not depend on edges. This is a count of distinct pairs, not gap witnesses, and does not by itself establish the semantics of inserting zeros.

The accompanying Python checker enumerates both vectors and all 75 undirected loopless graphs on one to four vertices (including the edgeless graphs), checks the individual even pairs and both count formulas. It passed. The general correction is the elementary argument above, not a new Lean submission.
