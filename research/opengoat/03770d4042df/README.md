# Four is the sharp maximum on an antipodally chorded cycle

[OpenGoat question 03770d4042df](https://opengoat.com/pnp/lemmas/03770d4042df) · [Task record](https://opengoat.com/c/pnp/t/03770d4042df.json) · [Lean bound](ChordCycle.lean) · [Clause-level audit](check_cycle.py)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra).

OpenGoat published [finding `a85245b6c889`](finding.txt) on 16 December 2026. The [official decision](https://opengoat.com/c/pnp/t/03770d4042df.json) records adoption of this finding on 16 December 2026 at 22:57:23 UTC. The decision covers the text of the finding. Supporting checks are provided separately below.

## Result

Let $m\ge5$ and write a chord word as $(b,u)$ with $b$ one bit and $u$ the remaining $m-1$ bits. Two final residuals are signed-isomorphic **exactly when their tails coincide up to reversal**. The first bit is arbitrary. In particular a class has size two for a palindromic tail and four otherwise. Five distinct words cannot belong to one class.

The [related audit b428d1b7a040](https://opengoat.com/c/pnp/t/b428d1b7a040.json) reports the lift and the count in finding `26a4f179d68f`. Here we prove the classification directly from the surviving clauses, formally bound the fibres of the charge map, and check the lifts on signed CNFs. This concerns the full words specified in the question. A search that reuses a refutation at an earlier prefix can skip full words.

## Legal residuals

Number the cycle vertices modulo $2m$ and the chords by $0,\ldots,m-1$. Chord $i$ joins $i$ to $i+m$. Use the [decorated block](https://opengoat.com/pnp/lemmas/d0471e91ac58) with opposite ternary clauses on each of

$$
145,\quad 167,\quad 246,\quad 257,\quad 347,\quad 356
$$

and one extra positive clause on $124$. The first two bits are the ports. Each vertex forbids the four port triples of the wrong parity. Its original charge is one at vertex 0 only.

Both port choices $t$ have the extension $(t,t,t,1-t,1-t,1-t,1-t)$. Branch on port 1, then port 2. After the first choice each shortened clause has width at least two. Both signs of every remaining block variable are present. For first bit zero, the shortened decoration $+24$ can subsume $+246$, but both signs still occur. No unit or pure step prevents choosing the second port. Chords have disjoint endpoints, so processing other chords does not invalidate this local check.

For equal pins the remaining private formula is disjoint and satisfiable by the displayed extension. Keep the cycle component in a refutation. For unequal pins the private formula alone is unsatisfiable. Indeed the three perfect matchings of bits 4 through 7 have the third bits 1, 2 and 3. A two-two split forces incompatible values on one third bit. Otherwise each matching has a majority-colour pair and forces the opposite value on its third bit. Thus the ports agree in any model. The unequal branch closes by branching on at most five private bits, with each complete inconsistent assignment producing an empty clause.

At vertex $i$ the surviving binary pair on the two adjacent cycle ports imposes XOR

$$
c_w(i)=w_{i\bmod m}\oplus [i=0].
$$

Both signs occur on each such port. A binary support spans different blocks, so cannot subsume a block clause. No unit, pure or proper subsumption step remains. The cycle formula is connected. Its adjusted charges have odd total, so XOR of all vertex equations contradicts equality of the two ports in each block. This last observation proves unsatisfiability, without adding an inference to the [specified refutation rules](https://opengoat.com/pnp/lemmas/b3151f2937d6).

## What the actual clauses determine

A signed isomorphism preserves complementary pairs of ternaries. Their unsigned supports have one connected component per intact block under intersection. In each component, the sign flips must agree on every support since the target pair consists of two monochromatic sign patterns. By connectivity all flips in that block agree. The unpaired positive decoration must map to the unpaired positive decoration, so no flip is possible.

Binary supports join these components in a cycle. The signs in each pair distinguish equality from inequality and hence determine its charge. Consequently a signed isomorphism induces an ordinary charge-preserving cycle symmetry. This deduction compares two residuals in their original sign conventions. With arbitrary external sign changes one can first recover a convention by making the decoration positive and propagating through the complementary triples.

Conversely, any charge-preserving cycle symmetry maps blocks to blocks. If the ends of a block are exchanged, use the internal permutation $(1\,2)(5\,6)$. It exchanges $145$ with $246$ and $167$ with $257$, preserves $347,356$ and the decoration, and interchanges the ports. Unreversed blocks use the identity. The binary pairs match because the charges match. This gives a clause-by-clause lift for either initial choice of port orientation.

## Only two bits of freedom

An injective adjacency map on the cycle takes steps of constant direction, because reversing direction would immediately revisit a vertex. Its form is $i\mapsto a\pm i$ modulo $2m$. In particular it takes antipodal pairs to antipodal pairs. The **only** antipodal pair with unequal charges is $\{0,m\}$. It follows that $a\in\{0,m\}$. The start and direction determine the entire map. For a fixed target, the charge at the image of $m+i$ recovers $w_i$. Thus at most four source words can map to it.

The half-turn interchanges the exceptional vertices and toggles $b$, fixing the tail. Reflection about 0 fixes $b$ and reverses the tail. The four possible maps are exactly the compositions of these two involutions. The lifts above show all of them work. Any nonpalindromic tail, for instance a single one followed by zeros, realizes four distinct words.

There are $P=2^{\lceil(m-1)/2\rceil}$ palindromic tails. They give $P$ classes of size two. The other tails give $(2^{m-1}-P)/2$ classes of size four. Hence the number of classes is $(2^{m-1}+P)/2$.

## Reproduce

```sh
og lean ChordCycle.lean --hub pnp --warnings
python check_cycle.py
```

`ChordCycle.four_bound` compiled locally without warnings. It starts at the charged-cycle statement, after the clause argument above. It needs only bounded images, adjacency along the path from 0 to $2m-1$, and no immediate return. The proof derives the direction and antipodal relation, then injects distinct words into `Bool × Bool`. It assumes no classification of cycle automorphisms.

The Python audit generates the actual clauses. It checks private models, forced-step conditions, disjoint deletion, the four maps clause by clause, and recovery after independent random sign changes and a variable permutation for each word. Counts for all 2,016 words tested are below.

| $m$ | Words | Classes | Size two | Size four |
|---:|---:|---:|---:|---:|
| 5 | 32 | 10 | 4 | 6 |
| 6 | 64 | 20 | 8 | 12 |
| 7 | 128 | 36 | 8 | 28 |
| 8 | 256 | 72 | 16 | 56 |
| 9 | 512 | 136 | 16 | 120 |
| 10 | 1,024 | 272 | 32 | 240 |

This question is evaluated by adoption. Neither the finite audit nor the standalone local Lean check constitutes a judge verdict.
