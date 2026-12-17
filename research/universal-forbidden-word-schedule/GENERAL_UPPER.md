# Shared labelled schedules for exact forbidden sets

Scope: [OpenGoat question](https://opengoat.com/c/pnp/t/d04c4a3f6ae0), independent follow-up to ranzevor's exact two-forbidden case. Use the whole cube, not a promise set. The acceptance function can change with the chosen forbidden set; the list of state labels cannot. Outputs and the start may be rewired. This is a mathematical argument and finite checker, not a Lean certificate.

Let s be the requested number of forbidden words and a = min(s, 2^k − s). Exchanging the output sinks shows that the optimum for s equals the optimum for 2^k − s. Construct the schedule for a minority set of a words.

At depth j in the fixed variable order use q = 2^(k − j), and define b_j as follows:

1. Take the positive multiset of costs containing binomial(q,l) copies of l for each 1 ≤ l < q. These are the possible nonconstant residual subsets of a q-point suffix cube, weighted by cardinality.
2. Count how many of the cheapest costs fit within budget a, capped by 2^j. Use exactly b_j copies of label j at depth j.

For a prescribed minority set, take its residual subset at each prefix. Distinct nonempty proper residuals need only one state per layer and have total cardinality at most a, because distinct residuals can be witnessed by distinct prefixes, and the original minority words are partitioned by prefixes. There are also at most 2^j prefixes. Empty/full residuals are wired to constant sinks. The two edges of a residual state lead to its two successor residuals or sinks. Thus the same schedule works for all requested sets, with at most sum_j b_j states. In particular this is no larger than the unmerged trie bound sum_j min(2^j,a); the last variable needs at most two nonconstant residuals, regardless of a.

With three forbidden words, the widths are 1,2, then 3 until the last layer, and finally 2, for k≥3. This gives W(4,k) ≤ 3k−4. Conversely each bit is essential for some three-forbidden set. If two labels occur once, keep those two bits free and choose exactly two diagonal forbidden points on their two-bit face and a third point off the face. The restricted function is XOR, which cannot be computed by a forward schedule with just one occurrence of each free bit: the first split's two residuals are opposite nonconstant functions of the second bit. This gives W(4,k) ≥ 2k−1 for k≥3. In particular W(4,3)=5, and W(4,4) initially lies in [7,8]. For k=2, complementing a singleton comparator gives W(4,2)=2.

The finite script checks every input for 3,450 forbidden sets: all proper nonempty sets through k=3 and sizes 2,3,4,13,14 at k=4. It tests the simultaneous fixed layer widths, not just individual decision-tree sizes.
