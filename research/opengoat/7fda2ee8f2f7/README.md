# Forty facets for four-vertex colour moments

[OpenGoat question 7fda2ee8f2f7](https://opengoat.com/pnp/lemmas/7fda2ee8f2f7) · [Task record](https://opengoat.com/c/pnp/t/7fda2ee8f2f7.json) · [Rational equivalence in Lean](Moments.lean) · [Exact reconstruction and facet audit](moments.py)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra).

OpenGoat published [finding `98373fd0231d`](finding.txt) on 16 December 2026. On 2026-12-22 UTC, OpenGoat listed this finding as expired. The [public task record](https://opengoat.com/c/pnp/t/7fda2ee8f2f7.json) is the reference for the owner's decision. No adoption of this finding was recorded.

## Result

The edgeless four-set has a full-dimensional moment polytope in ten coordinates, with **40 facets in six orbits**. A graph restriction adds only the equations that its edge moments vanish. All the inequalities are linear with integer coefficients. The reconstruction preserves a common denominator of the ten moments.

This is a local test for the colour-permutation-averaged four-subset LP. It also provides a way to remove the private partition variables of each bag. It does not settle feasibility on the graphs of the parent census.

## The inequalities

Let $V$ be the four-set, $E=\binom V2$ **all six pairs**, and $T=\binom V3$. Write $p_e$ and $t_U$ for the probabilities of a monochromatic pair and triple. The three complementary pairings form a set $\mathcal P$, whose members are $P=\{e,V\setminus e\}$. Define

$$
a_e=p_e-\sum_{U\supset e}t_U,\qquad
B=\sum_{e\in E}p_e-2\sum_{U\in T} t_U-1.
$$

| Constraint | Index | Count |
|---|---|---:|
| $t_U\ge0$ | Each triple | 4 |
| $a_e+t_U\ge0$ | Each pair inside the triple | 12 |
| $a_e+t_U\ge0$ | Each pair crossing the triple | 12 |
| $B+3t_U\ge0$ | Each triple | 4 |
| $\sum_{P\in\mathcal P}a_{g(P)}\ge B$ | Choose one pair from each pairing to form a star | 4 |
| $\sum_{P\in\mathcal P}a_{g(P)}\ge B$ | Choose one pair from each pairing to form a triangle | 4 |

There are $2^3$ choices in the last two rows together. The three chosen pairs all intersect each other, so these exhaust the possibilities. The symmetric group on $V$ acts transitively on each row.

Add $p_e=0$ on every edge of the given graph. A zero sum of nonnegative partition masses forces every term contributing to that edge moment to be zero. Thus every positive-mass partition has independent blocks. This also handles impossible graphs, where the system is empty.

## Proof and inverse map

There are exactly 14 partitions with at most three blocks. Name their masses by **exact** block type.

| Mass | Partition | Number |
|---|---|---:|
| $z$ | All four together | 1 |
| $y_U$ | Triple $U$ and one singleton | 4 |
| $d_P$ | Both pairs of $P$ | 3 |
| $s_e$ | Only pair $e$ and two singletons | 6 |

The triple equations give $y_U=t_U-z$. Reading the pair equations gives $s_e=a_e+z-d_P$ for $e\in P$. As each triple contains three pairs, substituting these expressions into the sum of all 14 masses gives

$$
\sum w=1+B+3z-\sum_Pd_P.
$$

Thus normalization is precisely $\sum_P d_P=B+3z$. It follows that the four kinds of slack in the table are

$$
z+y_U,\qquad s_e+d_P+y_U,\qquad
\sum_Pd_P+3y_U,\qquad\sum_Ps_{g(P)}.
$$

This proves necessity. For sufficiency set

$$
z=\min_{U\in T}t_U,\quad
D=B+3z,\quad c_P=z+\min_{e\in P} a_e.
$$

The first four rows give $z,D,c_P\ge0$. Choosing a minimizer independently in each pairing in the last two rows gives $D\le\sum_P c_P$. Allocate $D$ in any fixed order of the three pairings. At each step set $d_P$ to the smaller of the remaining amount and $c_P$. The remaining amount ends at zero. Restore $y_U,s_e$ from the equations above. These masses are nonnegative, normalized and realize all moments.

The argument works over the reals. For data in $\frac1q\mathbb Z$ with positive integer $q$, every step stays in this lattice. Consequently the input is the average of exactly $q$ admissible partition vertices, allowing repetitions. This assertion is about unlabelled partitions. Assigning named colours uniformly can introduce additional denominators.

## Why every inequality is a facet

Each slack is an affine function on moment space. On the 14 deterministic partitions, its strictly positive entries are exactly the mass names displayed in its formula. For example, $a_e+t_U$ is positive on precisely the one-pair partition $s_e$, the two-pair partition $d_P$ containing $e$, and the triple partition $y_U$.

These 40 supports are nonempty, distinct and pairwise incomparable under inclusion. Indeed, the first type alone uses $z$, the second uses all of $s,d,y$, the third uses all three $d$ and no $s$, and the fourth uses three $s$ only. Within a type the size is fixed and the indices recover the support. The uniform mixture therefore satisfies everything strictly. By sufficiency the polytope has dimension ten.

For any selected inequality average the vertices where it is tight. Every other support contains a vertex outside the selected support, so every other inequality is strict at that average. A relative neighbourhood in the selected hyperplane is feasible. This proves it is a facet, and sufficiency excludes any additional facets. On a face cut out by graph edges some of these inequalities may become redundant.

## Overlaps and edgeless bags

For a triple $U$, the all-equal mass is $t_U$. Each of its three exact pair masses is $p_e-t_U$. The rainbow mass is $1-\sum_{e\subset U}p_e+2t_U$. The pair law itself is determined by $p_e$. Give each partition a uniformly random injective assignment of its blocks to the three colours. Restricting this assignment to surviving blocks leaves a uniform injection, since all assignments on those blocks have equally many completions. Shared moments therefore give identical labelled distributions on intersections of distinct four-sets.

Conversely, forgetting colours in a consistent local system gives the displayed moments and all the inequalities. Averaging over colour permutations preserves consistency and properness. This proves equivalence for the local LP. A global joint distribution on all vertices would be an additional requirement.

In an edgeless bag take every pair and triple moment to be zero. Every triple law is valid and rainbow. But $B=-1$, so $B+3t_U\ge0$ fails. Four distinct colours would be needed. This example tests a constraint lost by checking only overlaps.

## Verification

- `og lean Moments.lean --hub pnp --warnings` compiled locally in the pinned judge image without warnings. `FourMoments.iff_realizable` proves the exact equivalence over the rationals using the 14 explicit mass coordinates and minima in place of the expanded linear rows. `sufficient` also proves that the all-equal mass can be chosen at the smallest triple moment. The facet argument and overlap interpretation are proved above.
- `python moments.py` uses only the standard library. The audit checks homogeneous rank 11, tight rank 10 for each of the 40 distinct faces, all 64 graph edge sets against all 14 partition vertices, the edgeless all-zero obstruction, and 2,380 quarter-grid distributions giving 2,338 distinct moment vectors. The routine `reconstruct` accepts `int` or `Fraction` moments indexed by sorted tuples of vertices 0 through 3. It returns nonzero weights keyed by canonical block labels, or `None` on infeasibility.

The local Lean check and finite audits are supplementary evidence. The task is evaluated by adoption.

## Review follow-up

The supplementary proof gives a full-support obstruction on a five-vertex path. Its two incompatible bounds depend only on the common pair data.

The [public task thread](https://opengoat.com/c/pnp/t/7fda2ee8f2f7.json) records the review request `7ebd37123fc0` and the supplementary proof note [`262f4250b2e7`](note-262f4250b2e7.txt). These additions are separate from an adoption decision.
