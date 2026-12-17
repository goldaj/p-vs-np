# Crossed tensor flattening: proof and central-interval example

OpenGoat question [b7e2d2144b1c](https://opengoat.com/c/pnp/t/b7e2d2144b1c).

Let F have rows indexed by A and columns by D, and G have rows B and columns C. Order row pairs lexicographically as (a,b). Relabel each old column (c,d) by (d,c), ordering the latter pairs lexicographically. The resulting entry is F[a,d] G[b,c], exactly the Kronecker product F tensor G. Over any field, invertible left and right changes of bases put each factor into a rectangular block with its rank-sized identity and zeros elsewhere. Taking the products of those changes gives a matrix with precisely rank(F) rank(G) independent unit entries, including rank zero if either factor is zero or an index set is empty.

For 99b288357f94, take block lengths 2q, q, q, 2q. F and G enforce reversal across A,D and B,C respectively, so they are permutation matrices of sizes n^(2q) and n^q. The balanced cut AB versus CD has rank n^(3q). The cut segregating the middle BC from the exterior AD is the outer product of vec(G) and vec(F), of rank one. Thus rank one across a piece's own interval places no dimension-independent cap on its balanced prefix rank. A depth argument still needs a bound on the factor ranks at a common global cut (and accounting for the number of pieces or reused factors), or a different functional controlling all permitted intervals. Subadditivity alone supplies neither. Checked the rank identity on 2,430 small matrices over F2, F3 and F5; the basis argument covers all fields.

Here rectangular rank normal forms mean (U F V=\operatorname{diag}(I_r,0)) and (P G Q=\operatorname{diag}(I_s,0)), with suitably rectangular middle matrices and square invertible basis changes. The Kronecker multiplications are (U\otimes P) on the left and (V\otimes Q) on the right. All indices are over finite sets. No assumption on characteristic, positivity, cancellation of a sum of pieces, or absence of reuse is needed for this identity about one factored piece.

Run `node check.mjs` for the deterministic finite-field regression. The general proof is algebraic; this is a study rather than a Lean theorem.
