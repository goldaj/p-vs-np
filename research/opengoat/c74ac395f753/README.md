# Pivotal parity in a canonical monotone read-once tree

[OpenGoat survey](https://opengoat.com/c/pnp/t/c74ac395f753) · [Exhaustive check through six leaves](pivotal.mjs). This answers the survey for constant-free AND/OR trees with disjoint leaves; it does not resolve the parent circuit-completion question.

## The exact characterization and the normalization

Gurvich's characterization says that a monotone Boolean function depending on all its variables admits a read-once formula exactly when every minterm and every maxterm intersect in one variable. See [Gurvich 1977, pp. 183–184](https://www.mathnet.ru/eng/rm3055) and [Karchmer, Linial, Newman, Saks and Wigderson, Theorem 1.1](https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/KLNSW93/paper.pdf#page=2) for the stated criterion. The pivotal argument below is not part of that criterion.

A reduced tree has internal degree at least two and alternating AND and OR labels (merge each parent-child pair with the same gate). Canonicality up to sibling order follows by looking at the minterm co-occurrence graph on the leaves. Two leaves occur together in some minterm exactly when their lowest common ancestor is AND: an OR minterm stays in one child, and an AND minterm is the union of one minterm from every child, which can be independently extended upward. An OR node takes the disjoint union of the child graphs, with connected children (leaves or AND joins); an AND node joins the child graphs, so the connected components of the complement identify its children. For two or more leaves these cases are mutually exclusive. Recursing recovers the reduced tree.

## Pivotal assignments

For a fixed leaf j, the other leaves split into the sibling subtrees along its path to the root. The root responds to j exactly if every sibling at an AND ancestor evaluates to 1 and every sibling at an OR ancestor evaluates to 0. Otherwise that ancestor fixes the result independently of j; if every sibling is neutral, each ancestor simply transmits the value of its path child. Every requested output is attainable on its disjoint variables.

* If each sibling is a leaf, all its variables are fixed by these requirements. There is one pivotal assignment, hence one parity.
* At an AND ancestor any nonleaf sibling has OR at its root. Start with all ones there, then turn one leaf to zero. A different root child stays all ones, so the required 1 is preserved and parity flips.
* At an OR ancestor any nonleaf sibling has AND at its root. Start with all zeros there, then turn one leaf to one. A different root child stays all zeros, so the required 0 is preserved and parity flips.

Other siblings may be held at any neutral assignments. In particular failure is already certified by a pair at Hamming distance one. The alternating condition is essential for the statement about the *given* tree: the raw tree j AND (x AND y) has a nonleaf sibling yet only x=y=1 is pivotal. After contraction it has only leaf siblings.

## Quantitative audit

For a nonleaf sibling with k children, its neutral fiber has absolute parity bias at most 1/(2^k−1). To see this for OR at value 1, use child counts p_i, q_i for truth and falsity. Summing the parity sign over the whole cube gives zero, so the OR-true signed sum is the negative of the OR-false signed sum. Falsity requires all children false and the signed sums multiply. The absolute signed sum of a child's false fiber is at most min(p_i,q_i): it is bounded by the false count and by the true count, since their signed sums cancel. The OR-true fiber size is the expansion of product(p_i+q_i) minus product(q_i), a sum of 2^k−1 monomials each at least product min(p_i,q_i). For AND at value 0 use all children true for the complementary fiber and the same argument. The global pivotal set is a Cartesian product, so its parity bias is the product of the sibling biases. A single nonleaf sibling ensures each parity has at least one third of the pivotal assignments; this is sharp for j AND (x OR y). This is an analytic proof, not a Lean theorem for the survey.

Running `node pivotal.mjs` enumerates labeled normalized trees through six leaves (1, 2, 8, 52, 472, 5,504 trees), evaluates each leaf for every assignment, and checks both the exact criterion and the multiplicative bias bound. For six leaves, 6,492 leaf/tree pairs have fixed parity and 26,532 admit both; 9,000 of the latter attain the one-third minority bound. The enumeration is a check, not the general proof.
