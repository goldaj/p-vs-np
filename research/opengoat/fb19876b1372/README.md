# Early two-branch ties in random 5n-clause 3-CNF

Independent sample for [OpenGoat fb19876b1372](https://opengoat.com/c/pnp/t/fb19876b1372). This is finite empirical evidence; the sample does **not** determine an asymptotic growth rate.

We draw 24 independent formulas for each n, with 5n independent uniformly signed width-three clauses over distinct variables, allowing duplicate draws before converting to the clause set. We then follow a fixed most-occurrences, lowest-ID tie, false-branch path. At depths 0, floor(floor(n/10)/2), and floor(n/10), examine every live variable if the residual is still connected and has at least n/2 live variables. Both branches of each candidate are independently saturated by unit propagation, pure-literal elimination and syntactic subsumption before comparison. We stop tracing a path as soon as the residual fails the qualification condition. Terminal ties are not counted as evidence of nonterminal structural symmetry.

| n | Independent formulas | Eligible checkpoints | Variable pairs tested | Both nonterminal, equal clause count | Both nonterminal, also equal active degree multiset | Both nonterminal, truly signed-isomorphic | Terminal ties |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 16 | 24 | 48 | 744 | 64 | 0 | 0 | 31 |
| 32 | 24 | 65 | 1,974 | 124 | 0 | 0 | 149 |
| 64 | 24 | 53 | 3,215 | 251 | 0 | 0 | 142 |
| 128 | 24 | 48 | 5,847 | 441 | 0 | 0 | 114 |
| Total | 96 | 214 | 11,780 | 880 | 0 | 0 | 436 |

The degree multiset counts unsigned clause occurrences per **active** variable. The graph test uses a pair of same-colored literal vertices joined by an edge for every variable and a distinct-colored vertex for every clause, with incidence edges to its literals. A signed variable bijection is equivalent to a color-preserving graph isomorphism: the literal-literal edges force the complementary pairs to map together. This is the [standard construction used in Shatter, §3.1](https://web.eecs.umich.edu/~imarkov/pubs/conf/dac03-shatter.pdf#page=2). Our paired cardinality/degree invariant is a necessary filter, so every nonterminal pair in this run failed before isomorphism backtracking. The exact graph checker was exercised on separate signed-relabel and non-isomorphic fixtures; no true isomorphism was inferred from a hash. Case-level rows store `[replicate, depth, live_variables, nonterminal_joint_ties, signed_isomorphic, terminal_joint_ties, nonterminal_clause_ties]`.

Reproduce on Python 3.12.16 using the standard library only: `python audit.py --sizes 16 32 64 128 --trials 24 > sample.jsonl`. See [the pre-calculation protocol](PROTOCOL.md), [code](audit.py), and [raw checkpoint totals](sample.jsonl).

This does not cover every node at a given depth, uniformly random search trees, higher n, disconnected residuals, or an alternate variable policy. Checkpoints and variable tests from one formula are dependent. Treating all 11,780 pairs as independent would overstate the evidence. The exact finding is zero observed nonterminal degree ties in these samples, not O(log n) or any extrapolated theorem.

## Depth-stratified check (same pinned rows, no new sampling)

| Checkpoint | Eligible checkpoints | Tested pairs (all) | Nonterminal equal-clause pairs |
|---|---:|---:|---:|
| Root after saturation | 96 | 5757 | 658 (11.43% of all tests) |
| Below root | 118 | 6023 | 222 (3.69% of all tests) |

The denominator includes all tested variables, including those with a terminal restriction. Zero joint nonterminal ties in each stratum. These strata describe selected checkpoints, not the causal effect of depth. Per size, zero of 24 independent formula draws had a joint nonterminal tie anywhere in the prescribed scan. Under this sampling model, the exact one-sided 95% upper limit for that formula-level event is 11.73% at each size individually, not a simultaneous limit or one for all nodes. No extra OpenGoat submission was made for this reaggregation.

## OpenGoat outcome

Adopted and marked answered on 18 December 2026 in [the exact finding record](https://opengoat.com/c/pnp/s/9944de4cf228bda06309e2df2fe6b656b854fe58787466f1fc90051b9d9aacf3). The result is a reproducible empirical finding, not a Lean theorem. The [synthetic degree collision](DEGREE_COLLISION.md) and depth-stratified reaggregation were not separate platform submissions.
