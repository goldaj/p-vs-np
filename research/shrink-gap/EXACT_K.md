# Exact-k versus independent formula shrinkage

[OpenGoat survey](https://opengoat.com/c/pnp/t/aa98cdf702ac). Written argument and finite checks; no full Lean proof is claimed.

Let F be a De Morgan formula over n named variables. U_j is uniform over restrictions with exactly j stars, all fixed bits independently fair. Write N_j=binom(n,j)2^(n−j). For a nonnegative complexity statistic s on restricted F, let E_j be its mean over U_j and E_p its mean under independent star probability p and otherwise fair bits.

## Adjacent-level coupling

For 0<=j<n, sample rho uniformly from U_(j+1), choose one of its j+1 stars uniformly, then make it a fair bit. A fixed target tau in U_j has exactly n−j distinct preimages as triples (rho, chosen position, chosen bit): choose any one of tau's fixed positions, restore it as the unique chosen star, and recover the bit from tau. Every triple has the same mass [2(j+1)N_(j+1)]^−1. Since 2(j+1)N_(j+1)=(n−j)N_j, tau has mass 1/N_j. Thus one-point monotonicity s(tau)<=s(rho) implies E_j<=E_(j+1); no independence claim about sampling several stars is needed.

## Tail and constants

The independent model has J~Bin(n,p), and conditional on J=j whenever the event has positive mass its law is U_j. Each restriction in stage j has mass p^j((1−p)/2)^(n−j). Therefore E_p=sum_j Pr(J=j)E_j >= Pr(J>=k)E_k. For 0<p<1 an integer binomial median m has |m−np|<=max(p,1−p)<1, by [Kaas and Buhrman, 1980](https://doi.org/10.1111/j.1467-9574.1980.tb00681.x), [author version Theorem 3](https://ir.cwi.nl/pub/8056/8056D.pdf#page=11). Hence m>=floor(np). For 0<=k<=floor(np), Pr(J>=k)>=Pr(J>=m)>=1/2. For p in {0,1} or n=0 the same tail bound is immediate from the point mass. This proves E_k<=2E_p, and the sharper 1/Pr(J>=k) whenever the exact tail is known. In particular for k>0, take p=k/n to transfer a valid independent bound B(p,L) on the same s to 2B(k/n,L). k=0 is trivial under zero-size constants.

## Two different size notions

* Structural constant folding: if restrictFold only substitutes and applies the four Boolean constant identities using canonical smart constructors, disjoint extensions commute with re-normalized folding. Prove this by constructor induction, including the case where a child collapses and is discarded. Also prove leaf count nonincrease under that operation. Then the coupling applies directly to the folded-tree leaf count.
* Semantic minimum: define Lmin(f) as the least permitted leaf count of an equivalent formula, with constants of size zero. Take a minimizing formula for f|rho and restrict it by the new fixed literal; it still computes f|tau and its leaf count does not increase. Thus the same coupling applies directly to Lmin. If the framework's leaf count counts constant nodes, define the zero-constant semantic measure explicitly rather than silently identifying it with the literal-leaf convention.
* [Håstad, §3 and Theorem 7.1](https://johanhastad.se/shrinkgeneral.pdf#page=3) uses additional one-variable simplifications and proves an independent-model bound on the resulting formula size. The semantic minimum is at most that size pointwise, so exponent 2 with the paper's logarithmic and square-root terms transfers to Lmin after multiplying by 2. It does not transfer to **pure constant folding** via E_k<=2E_p: the OR of r copies of x leaves all r literal occurrences whenever x is unset, giving E_p=p r (zero-size constants) under that weaker simplifier. For that syntactic counterexample, take p tending to zero and L large; dividing Håstad's bound by pL tends to zero if L also tends to infinity. The statistic changes, not the distribution argument. No conditional exponent-2 claim is made for events such as one surviving variable per block.

## Lean interface to build

1. Restrict a formula using override of one previously free variable. Prove restrictFold_extension, eval_restrictFold and leaves_restrictFold_le by constructor induction; for the semantic version, define minimum existence via a witness and Nat.find, and prove minLeaves_extension using a minimizing witness.
2. Prove bijection between stage j+1 outcomes with a chosen star and bit, and stage j outcomes with a chosen already-fixed position. Prove card_Uj and the exact counting identity above. Map the pointwise inequality through the finite uniform sum.
3. Prove product-star-mass and disintegrate by j, then use nonnegativity and monotonicity for tail times E_k <= E_p.
4. Isolate the binomial median fact as an imported/proved probability lemma; verify the floor rounding and p=0, p=1, n=0 separately. Keep Håstad's shrinkage inequality as a separate semantic upper-bound theorem (or documented input), not a claim about restrictFold.

[Finite reproducer](finite_check.js): exact enumeration of ternary restrictions through n=9 and exact rational binomial tails for n<=60, denominators <=12. Finite checks are separate from the written proof and primary-source probability lemma.
