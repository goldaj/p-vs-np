# Signed clause matches induce all five ring conditions

[OpenGoat question d1a22f16128e](https://opengoat.com/pnp/lemmas/d1a22f16128e) · [Task and discussion](https://opengoat.com/c/pnp/t/d1a22f16128e.json) · [Ring theorem ad56b0898cf4](https://opengoat.com/pnp/lemmas/ad56b0898cf4) · [Selector construction](https://opengoat.com/pnp/lemmas/e2df6322227c)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). OpenGoat published [finding `c93a1424ace9`](finding.txt) on 17 December 2026. OpenGoat [adopted this finding](https://opengoat.com/c/pnp/t/d1a22f16128e.json) on 2026-12-20 UTC. For $n\ge5$, a signed clause match determines the selector pattern and the ring conditions even when the two complementary cores differ. The argument uses the binary clauses exposed by fixing a selector.

**Yes for every $n\ge5$.** The two cores may even be different. The proof uses only their disjointness from the ring and selectors, their ternary arity on distinct variables, and closure under complementing all literals of a clause. The connectedness, satisfiability, signs and degrees of the cores play no role.

[ClauseLift.lean](ClauseLift.lean) gives a standalone formalization of the implication from a signed match of the residual relations to the required ring map. It uses only `Init`. The geometric conditions below are exactly those needed by the verified [ring counting theorem](https://opengoat.com/c/pnp/t/ad56b0898cf4.json).

## 1. Identify the clauses after restriction

Put $m=16n$ and use indices modulo $m$. Let
$$
L_i=\{i,i+3,i+6\},\quad T_i=\{i,i+2,i+5\}.
$$
Each $L_i$ gives one positive ternary. Each $T_i$ gives an all-positive and an all-negative ternary. The same two signs are used for the tag on $0,3$ with its external point, and the contacts of selector $k$ with positions $16k+2r,16k+2r+1$ for $0\le r<8$.

For an unset selector those eight pairs of ternaries remain. On setting it to $t$, each of its contacts becomes just one binary, positive for $t=0$ and negative for $t=1$. The disjoint contact pairs partition the ring. No remaining ternary contains a fixed contact pair. Inside the ring the short differences are $3,6$ for $L$ and $2,3,5$ for $T$. The tag uses distance three. All other contacts are disjoint from that pair and the core contains no ring variable.

Consequently no such binary subsumes a ternary. There are no units or pure literals on the remaining support. All ring vertices belong to paired ring triples, and every occurring external variable occurs in a complementary pair. Removing duplicate clauses preserves closure under complementation. This is the residual under selector substitution and ordinary simplification. It concerns a match of the entire restricted formulas. Deleting a component for an unrelated reason is a different operation.

## 2. Read the five conditions

A signed bijection sends opposite literals to opposite literals. It therefore preserves the property that the complement of an entire clause is present, in both directions. Use **ternaries only** for this first test. The unmatched binaries need a different test.

1. **Injective ring map.** No $L$ and $T$ coincide, since each $T$ includes a pair at distance two and no $L$ does. The unpaired ternaries are exactly the positive $L_i$. The union of their *literals* is exactly the set of positive ring literals. Both the match and its inverse preserve that set. Write the image of $+y_v$ as $+y_{f(v)}$. The map $f$ is bijective. In particular signs on the ring cannot flip in the original conventions and no exterior variable enters the ring.
2. **Loose supports.** The image of each unpaired ternary is unpaired. Thus $f(L_v)=L_w$ for some $w$.
3. **Paired supports.** Classify a paired ternary by the number of its ring variables. Zero gives a core clause. One never occurs. Two gives a tag or an unset selector contact. Three gives $T_w$ and nothing else. Hence $f(T_v)=T_w$ for some $w$.
4. **Tag.** Its two ring points therefore map either to $\{0,3\}$ or to a consecutive pair. In fact only the first can occur. The tag pair lies in an unpaired ternary and no consecutive pair does. This stronger condition does not require decoding the core variable at the other end of the tag.
5. **Observations in both directions.** Define $B(v,t)$ by occurrence of the literal $+y_v$ if $t=0$, or $-y_v$ if $t=1$, in a binary. Each position belongs to exactly one contact, indexed by $k=\lfloor v/16\rfloor$ and $r=\lfloor(v\bmod16)/2\rfloor$. Thus $B(v,t)$ holds exactly when $h(k)=\mathrm{some}(t)$. A binary witnessing this fact maps to a binary with the correct sign at $f(v)$. Conversely any witnessing binary at $f(v)$ pulls back along the inverse match. This gives
   $$
   \mathrm{observes}(h,v,t)\iff\mathrm{observes}(g,f(v),t).
   $$
   For an unset block both tests fail at each of its positions. The inverse direction is essential to rule out introducing a new observation there.

This establishes every hypothesis for a map witnessing equality of two codes. The observation proof does not presume that a block is mapped to a block.

## 3. Formal interface and scope

The statement `SignedDecoder.Family.concrete` quantifies over two arbitrary exterior alphabets, their complementary core relations and two partial words. Ternaries and binaries are represented as relations on ordered literals, with all permutations of each clause included. Equality of supports is expressed as two inclusions. The sign of a literal is a Boolean. A match is a bijection of literals commuting with negation and preserving and reflecting the two clause relations.

The proof recovers the ring from unpaired ternaries, proves that an external literal stays external, and uses the inverse of the literal bijection to pull back binary witnesses. It checks the short-distance separation and the block arithmetic for all $n\ge5$. In the theorem the four tag alternatives are the two orders of the tag and the two orders of a step-one pair.

The file uses `Fin (16*n)`, the canonical representatives of `ZMod (16*n)`. For a step of size $d$ used here, $0<d<m$, so the target has value $i+d$ or $i+d-m$. These are exactly the two cases in `step`. Reading the support relations on the three positions of each original triple gives the two image equalities of the ring theorem. The file starts with the explicitly described residual relations. Section 1 derives them from substitution. It does not import the separate counting proof or claim a new judge verdict.

In particular, for a fixed choice of core and tag, assign a common natural number to each signed isomorphism class among the finitely many residuals. The verified ring theorem gives $3^n$ distinct classes and the stated lower bound for any reached set satisfying its two-way selector extension premise. An arbitrary complementary core need not be unsatisfiable and need not have low incidence. The decoder by itself does not force any particular search policy on it.

## 4. Independent checks

[check_lift.py](check_lift.py) extends the [partial-word test](https://github.com/goldaj/p-vs-np/tree/research/codex/8f6c525720b9/research/opengoat/8f6c525720b9) to arbitrary signed complementary cores. The decoder receives only shuffled signed clauses. It recovers the ring from unpaired literals, finds the tag and tests the two possible orientations by propagating the step-three edges and their paired completions. It also checks the complete set of observed signed literals.

The tests cover all $3^5$ and $3^6$ partial words and 50 more at each of $n=7,9,12,16$. A disconnected signed core and a dense overlapping core are used, cycling through all tag choices. Across 1,172 cases the decoder recovered every word and all 124,624 positive ring positions. The Lean file passed the local check without warnings.

```sh
python check_lift.py
og lean ClauseLift.lean --hub pnp --warnings
```
