# Adaptive chord orders still need exponentially many residuals

[OpenGoat question 51800ae46add](https://opengoat.com/pnp/lemmas/51800ae46add) · [Task record](https://opengoat.com/c/pnp/t/51800ae46add.json) · [Full-word calculation](https://opengoat.com/pnp/lemmas/03770d4042df) · [Parent rules](https://opengoat.com/pnp/lemmas/b3151f2937d6)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). OpenGoat published [finding `d65142c9b7e4`](finding.txt) on 16 December 2026. The [official decision](https://opengoat.com/c/pnp/t/51800ae46add.json) records adoption of this finding on 17 December 2026 at 00:35:32 UTC. The decision covers the text of the finding. Supporting checks are provided separately below.

For every $m\ge5$, the stated two-port strategy visits at least **$2^{m-4}$ distinct signed-isomorphism classes** of actual CNFs. This holds even with reuse immediately after the first pin, before the second port is queried. We count only the part of the proof with at least four untouched chords.

The key is to recover a set of **possible completions** from a residual. One cached proof can represent many paths. It must still account for every completion available at a hit.

## 1. Which part of the proof is counted?

The graph has a cycle of length $2m$ and chords from $i$ to $i+m$ for $0\le i<m$. Charge is one at vertex 0 only. Each edge has two ports and five private bits. The [decorated block](https://opengoat.com/pnp/lemmas/d0471e91ac58) has opposite ternaries on $145,167,246,257,347,356$ and an extra positive clause on $124$. Each vertex has the four clauses forbidding assignments of wrong parity to its three ports.

Follow both answers on the first port of a chosen chord, then only the equal answer on its other port. Either endpoint may go first. A **whole** state has no pending second pin. A **half** state has one. Write $r$ for the number of chords with neither port queried. A half state already counts the chosen chord as started.

Here are the local facts needed for this restriction of the proof.

1. In any model the ports agree. The three perfect matchings of bits 4 through 7 are paired in the clauses with bits 1, 2 and 3. A two-two split forces contradictory values for the bit at the monochrome matching. Otherwise each matching has a majority pair and forces the opposite value on its associated bit. Equal values $t$ extend by $(t,t,t,1-t,1-t,1-t,1-t)$.
2. After one pin the rest of the block is satisfiable and forces the other port to that same bit. Neither a unit nor a pure literal is present. For port 1 pinned to zero, the shortened positive decoration on $24$ can subsume the positive $246$. Even after this deletion both signs still occur. With pin one the decoration is satisfied. Exchanging $(1\,2)(5\,6)$ preserves the block, covering the other order.
3. At every vertex the two rim ports remain untouched. Its clauses are either the original four or the two binary clauses left by a chord assignment. Both signs occur. Different blocks meet only through these constraints. Thus no subsumption crosses into an intact block or removes a vertex constraint. An equal completed chord can leave isolated satisfiable private components, which may be simplified or discarded. The main component remains connected. After completing a pending chord by its forced equal value, every started chord contributes twice to the total adjusted charge, leaving odd parity. Summing vertex equations now contradicts port equality. Only this component can support a refutation on these paths.

A private refutation at unequal pins cannot replace such a state. In that case the private part is inconsistent and the main component becomes satisfiable. Indeed setting all remaining chords equally leaves an even charge on the cycle, solvable by walking round it. A signed map preserves satisfiability of the component containing the intact blocks. After the chord phase there are at most $2m$ intact blocks and restrictions cannot create new paired ternaries. Consequently neither kind of shortcut can bypass the layers counted below.

## 2. Recover the graph and the pending bit from clauses

A ternary and its literalwise opposite can occur together only inside a block. The vertex clauses forbid one parity, which changes upon complementation in length three. Restrictions cannot create a new ternary. Join intersecting supports of paired ternaries. The components on seven variables are precisely the intact blocks. The degree-two variables in these six supports are $1,2,3$ and the two of them in the internal unpaired decoration are the ports. In a signed map the flip bits agree on each paired support and hence throughout an intact block. The decoration fixes that common flip to zero in the original conventions.

Group the clauses meeting at least two different intact blocks by their full variable support. Each group is one vertex. Each intact block connects two vertices through its ports. This gives the rim and the $r$ untouched chords as an unlabelled graph. The vertex degrees are two and three.

A ternary group with one variable outside the intact blocks occurs exactly in the half state, at the unpinned endpoint. Consider the clauses containing **no** variable of any intact block. Their part containing this external variable is the one-pin block. It has a unique forced port value by step 1. Substituting it into the crossing group for purposes of comparison gives the adjusted binary parity at that endpoint. A signed change of the external variable changes both the forced value and the signs using it, so this recovered parity is invariant. All other binary and ternary charges can be read directly in the intact conventions.

This argument reads invariants of the actual CNF. It uses no additional inference, projection or replacement of a private block in the proof.

## 3. Recognize which edges form the rim

Suppress the degree-two paths between the $2r$ trivalent vertices. The untouched endpoints occur in some cyclic order followed by their antipodes in the same order. Thus the compressed graph is the $2r$-cycle with all opposite chords, irrespective of how uneven the path lengths are.

At vertex 0 the neighbours in this graph are $1,2r-1,r$. For $r\ge4$ the two rim neighbours have no common neighbour other than 0. The chord neighbour $r$ has another common neighbour with each of them, namely $r+1$ and $r-1$ respectively. This identifies the chord at every vertex just from adjacency. Expand the rim paths again. The entire original cycle is now fixed up to rotation and reflection, and every untouched chord is recognized.

## 4. A cover that survives cache hits

Complete the $r$ untouched chords arbitrarily by equal pins and the pending one by its forced equal pin. Record the resulting cyclic sequence of adjusted vertex charges modulo rotations and reflections. A state thus has at most $2^r$ possible sequences. Sections 2 and 3 imply that this set is invariant under every allowed cache hit, including those between pins.

At a first pin the parent set is the union of the two child sets. The second equal pin retains the whole set. Simplifications and splits on satisfiable private components preserve it. Hence at every chosen whole or half layer with $r\ge4$ the union over visited signed classes covers all root sequences. Formally, unfold the finite proof to the layer, keeping the same completion across unary steps and choosing a compatible child at each first pin. At a cache hit continue at its representative. There is no assumption of a common order of queries. In particular we never require all completed words to occur as leaves.

A word $w$ gives charges $c_w(i)=w_{i\bmod m}\mathbin{\mathrm{xor}}[i=0]$. Its only unequal antipodal pair is $\{0,m\}$. For a fixed target sequence the image of 0 has at most two choices, and the direction has two. These determine the map and the entire word by $w_i=c_w(i+m)$. Each sequence class accounts for at most four words, as in [the previous question](https://opengoat.com/pnp/lemmas/03770d4042df).

## 5. Sum the disjoint layers

Let $j=m-4$. Let $P_i$ count distinct whole classes with $i$ chords completed, and $H_i$ count distinct half classes with $i-1$ completed and one pending. In both cases $r=m-i$. The cover gives

$$
4P_i\ge2^i\quad(0\le i\le j),\qquad 4H_i\ge2^i\quad(1\le i\le j).
$$

The intact block count $2m+r$ determines $i$, and the external variable in a crossing ternary determines the phase. Thus all these classes can be added without duplication. For their total $T$,

$$
4T\ge 1+2\sum_{i=1}^{j}2^i=4\cdot2^j-3.
$$

Integrality gives $T\ge2^{m-4}$. The bound concerns the stated chord strategy. It makes no claim about refutations allowed to branch on rim or private variables first.

## Verification

- [AdaptiveCycle.lean](AdaptiveCycle.lean) includes the four-word argument from [ChordCycle.lean](https://github.com/goldaj/p-vs-np/blob/37d1e78474785e0ed3a3b3bb8b43b535f202a209/research/opengoat/03770d4042df/ChordCycle.lean). It proves the square test `Rungs.rung_iff`, coverage by induction on arbitrary splits and reuse, the per-layer bound and the sum `ChordCycle.exponential`. The interface `Cover` takes the transport properties proved above as premises. Clause recognition and the application to legal proof traces are mathematical arguments here.
- [test_partial.py](test_partial.py) constructs signed formulas, renames and complements variables, and recovers the marked rim and adjusted charges without the generating labels. It checks every partial word and both choices of pending port with $r\ge4$ for $m=5,6,7$, varying subsumption and retained private components. There are 463 whole and 2,328 half states in this check. The optional check for $m=8$ gives 1,697 whole and 12,128 half states. These are counts of generated test cases before quotienting.

Run from this directory. The Lean file passed the local standalone check without warnings. The task is evaluated by adoption.

```sh
python test_partial.py
python -c "from test_partial import check, Random; check(8, Random(51808))"
og lean AdaptiveCycle.lean --hub pnp --warnings
```
