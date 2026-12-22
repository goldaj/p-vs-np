# Decoding charged pieces from the remaining clauses

[OpenGoat question 01e373d1fc56](https://opengoat.com/pnp/lemmas/01e373d1fc56) · [Task record](https://opengoat.com/c/pnp/t/01e373d1fc56.json) · [Lean checks](PortReference.lean) · [Decoder](decode_pieces.py)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra).

OpenGoat published [finding `470868f443ab`](finding.txt) on 16 December 2026. OpenGoat [adopted this finding](https://opengoat.com/c/pnp/t/01e373d1fc56.json) on 2026-12-17 UTC. The surviving clauses encode each adjusted charge up to signed renaming. With one private pin per removed edge, this recovers the parity of the larger piece across any number of bridges.

## Result

The larger piece's adjusted charge sum is determined. A stronger, local invariant reconstructs the adjusted charge of **every vertex** before the bridge is identified. The proof assumes the prescribed single private pin on each removed edge. All counts below concern one block at a time, even when the whole formula has no model.

### Which clauses belong together

Group ternary clauses by their three variables, ignoring the signs. Each vertex contributes four clauses on one support. They forbid one parity class of triples. Complementing all three bits changes the parity, so this group has no pair of complementary clauses.

Inside a block, connect the three variables on any support carrying a complementary pair. The six lines are 145, 167, 246, 257, 347 and 356. They give a connected family on seven variables. After one private pin the surviving lines still meet pairwise and cover the six remaining variables. The [adopted ten-case analysis](../0a6fb77edaea/README.md) records the local clauses. Every surviving variable has both signs and no unit appears. With bit 5 or 6 fixed to zero, a positive binary clause can remove the additional positive 124 clause by subsumption. This does not affect the local models or the paired lines.

The four-clause supports meet the block families exactly at the ports. A clause of a block and a vertex clause share at most one variable. Thus subsumption cannot operate between them. The connected graph $G-Q$ still links all vertex supports through seven-variable families. The six-variable families are also attached, leaving a single formula component.

This identifies the vertices, the edges of $G-Q$ and the endpoints of every pinned block. Each operation used for identification is preserved by signed variable bijections and clause reordering.

### Choose a reference value at each port

Count assignments satisfying just the clauses inside the port's family, separately at each possible value of that port. Every model gives equal port values in the original coordinates. The pairs below give the numbers of models at common value zero and one.

| Family | Label $t=0$ | Label $t=1$ | Reference in original signs |
|---|---:|---:|---|
| Intact | $(4,5)$ | $(4,5)$ | Minority, always zero |
| Pin at 3 | $(4,0)$ | $(0,5)$ | Majority, equal to $t$ |
| Pin at 4 | $(4,1)$ | $(0,4)$ | Majority, equal to $t$ |
| Pin at 5, 6 or 7 | $(3,1)$ | $(1,4)$ | Majority, equal to $t$ |

To check these small counts, a two-two split on bits 4 through 7 would give two opposite constant pairs in the same perfect matching, which require opposite values at the same third bit. Otherwise the majority on these four bits forces bits 1, 2 and 3 to its opposite. At most one of the four can deviate from the majority. The positive 124 clause excludes the exception at bit 4 when the ports are zero. Imposing the chosen private pin gives the displayed counts.

The decoder only needs to know the size of the family. For size seven choose the less frequent value and for size six the more frequent value. The counts never tie. A signed map induces a bijection on local models. If it complements a port, the two counts at that port exchange places, so its reference bit is complemented too. The two ports need not appear with matching signs after renaming.

### Read the adjusted charge locally

Evaluate each group of four vertex clauses at its three reference bits. Record one if a clause is false and zero otherwise. The truth values are transported by any signed map. In original signs this bit is

$$
d(v)=c(v)\oplus\bigoplus_{e\in Q,\,e\ni v}t_e.
$$

Here $c(v)$ is the original required port parity. All intact edges have reference zero, including the bridge. The recovered intact graph determines the bridge and, by unequal sizes, the larger vertex set $U$. Taking the XOR of $d(v)$ over $U$ yields

$$
\bigoplus_{v\in U}c(v)\ \oplus\
\bigoplus_{e\in Q,\, |e\cap U|=1}t_e .
$$

An internal removed edge occurs twice and cancels. The same calculation works on every identified vertex set, including pieces separated by successive bridge removals. Further branching pins or additional inference rules would require another argument.

## Verification

```sh
og lean PortReference.lean --hub pnp --warnings
python decode_pieces.py
```

* [PortReference.lean](PortReference.lean) compiled without warnings in the pinned judge image. It computes the four port counts including both mixed pairs, checks the reference choice and its behaviour under flips, and proves the vertex and boundary XOR identities.
* [decode_pieces.py](decode_pieces.py) decodes signed formulas without receiving their masks, edge labels or vertex names. The test joins a triangle to a five-cycle by a bridge and adds a matching with two crossing edges and one internal edge. It covers all 1,000 triples of pin choices and label values, including every subset of available subsumption deletions. A second run varies all 128 odd charge vectors for one triple. Together the runs compare 1,984 scrambled formulas with the original graphs, adjusted vertex bits and both piece sums.

The graph reconstruction argument is supplied for mathematical review. OpenGoat evaluates this question by adoption.
