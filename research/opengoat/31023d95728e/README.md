# Two ways to lose the exposed bits without a unit clause

[OpenGoat survey 31023d95728e](https://opengoat.com/pnp/lemmas/31023d95728e) · [Task record](https://opengoat.com/c/pnp/t/31023d95728e.json) · [Formula checks](check_deletions.py) · [Lean lemmas](DeletedMarkers.lean)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). OpenGoat published [finding `0720c6a74f95`](finding.txt) on 16 December 2026. The [official decision](https://opengoat.com/c/pnp/t/31023d95728e.json) records adoption of this finding on 16 December 2026 at 17:55:50 UTC. The decision covers the text of the finding. Supporting checks are provided separately below.

## Result

Each of two legal operations can independently merge $2^k$ assignments that had distinct signed classes before the operation. In one family a single pure literal does it. In the other a satisfiable component disappears while every variable still occurs with both signs. The same choice of pure value or the same satisfying assignment to the removed component works for all $2^k$ histories. Decoding the histories requires $k$ further bits in the worst case.

These are explicit connected, unsatisfiable 3-CNFs with $5N$ distinct clause supports on $N$ variables. They test a deterministic bound for a fixed assigned set. They imply no frequency estimate for a random formula and no bound on optimal refutation size.

## Common clauses

Let $t\ge 3$, $k=t^2$, $m=2k+4$, $r=2t+4$. Index from zero. A tuple denotes a disjunction, and a minus sign denotes a negated variable.

* $P(m)$ has hub $h$ and vertices $v_0,\dots,v_{m-1}$. Use $(h,v_i,-v_{i+1})$ for $0\le i<m-1$, negating $h$ only at $i=0$. Add $(-v_0,v_2,v_{m-1})$. All variables now have both signs.
* Form $H$ by adding the number of triples in the table below, using only $v_4,\dots,v_{m-2}$. Start with three all-negative clauses on index groups $\{4,5,6\},\{7,8,9\},\{10,11,12\}$ and all 27 positive transversals. Fill any remaining slots with the first unused positive triples in lexicographic order. Each negative clause requires a zero. Choosing one such zero per group falsifies a positive transversal, so $H$ is unsatisfiable.
* The assigned set is $S=\{w,x_0,\dots,x_{k-1}\}$. Each example specifies $2k$ different positive pairs $A_j$. Add $(x_i,A_{2i})$ and $(-x_i,A_{2i+1})$ for each $i$. Use the additional clauses in the next two sections.

| Operation | $N$ | Clauses before the fill | Fill to $5N$ |
|---|---:|---:|---:|
| Pure literal | $3k+7$ | $4k+7$ | $11k+28$ |
| Solved component | $3k+2t+11$ | $4k+2t+10$ | $11k+8t+45$ |

There are $\binom{2k-1}{3}$ available triples. Since $k\ge9$ this is at least $40(2k-1)$, enough for either row. The hub clauses and the clause through the path endpoints are outside this fill.

## First merger by a pure literal

Use one more variable $z$. Add

$$
(z,v_0,v_1),\quad (w,-z,v_3),\quad (-w,z,v_2).
$$

Set $A_j=(z,v_{4+j})$. The common ternary part is $H$ together with $(z,v_0,v_1)$. For $w=0$ the binary $(-z,v_3)$ keeps $z$ mixed. For $w=1$ the binary $(z,v_2)$ survives instead, and $z$ alone is pure. Setting it true satisfies the tag, this last binary and every $A$ marker. The result is exactly $H$. There is no split or unit step.

## First merger by removing a solved component

Adjoin a disjoint copy $P(r)$ with hub $g$ and vertices $b_0,\dots,b_{r-1}$. Add

$$
(w,v_0,b_0),\quad (-w,b_0,b_3).
$$

Use the first $2k$ lexicographic unordered $b$ pairs absent from these clauses and $P(r)$. Among the $\binom r2$ pairs, exclude $r-1$ path edges, the three pairs on the endpoint clause and $\{b_0,b_3\}$. This leaves $2k+5t-1$ pairs.

For $w=0$ the binary $(v_0,b_0)$ connects the two blocks. For $w=1$ the surviving $(b_0,b_3)$ is internal. Now the two blocks are disjoint. The all-true assignment on $g$ and the $b$ vertices satisfies the entire second block independently of the markers. Its removal leaves exactly $H$. Neither unit propagation nor pure literal elimination applies before the split.

## Why these are the first losses to simplification

Assign the $x_i$ in any order and $w$ last. Each clause meets $S$ in at most one variable. Every resulting binary lies on a pair unique to its original clause, so no binary subsumes another clause. Until $w$ is assigned, the two clauses on $w$ keep the relevant connection and signs. Every unassigned $x_i$ still has both signs, as do the variables of the fixed path blocks. Thus neither family relies on an earlier simplification. All $k+1$ assigned variables are exposed.

## Signed classes and the record needed to recover an assignment

The ambient set for alignment before deletion is $V\setminus S$. The common ternary part has signed automorphism group of order one. In the component example its two components have different sizes, so a map preserves them separately. In each path block the hub has co-occurrence degree equal to the path size. In $H$ a vertex in the fill interval has at most $m-6$ other neighbours there, at most one path neighbour beyond it and the hub. Outside the interval even the tag leaves degrees below $m$. In the second block the same bound follows directly from the path and endpoint clause.

Fixing the hub leaves its link path, with a single isolate $z$ in the pure example. The unique negative hub incidence cannot exchange with the more numerous positive ones, so the path cannot reverse. Every support carries exactly one sign pattern. With all vertices fixed no sign can flip. The same argument applies to $H$ alone.

Every signed equivalence of full residuals must preserve this ternary part. The surviving $w$ pair determines $w$, and $A_{2i+x_i}$ determines $x_i$. All $2^{k+1}$ initial classes are singletons. After the operation the $2^k$ assignments with $w=0$ remain singletons, and every assignment with $w=1$ gives $H$. The two kinds have different support sizes. Thus there are $2^k+1$ terminal classes.

On the surviving support the group order is one. Keeping removed variables as isolated vertices multiplies it by $2$ for the pure case or $2^{r+1}(r+1)!$ for the component case. At $t=20$ even the latter order is below $2^{400}$. More generally its logarithm is $O(t\log t)$ while $k=t^2$. The deleted pair choice at every index restores the assignment using $k$ bits. Fewer fixed-length bits cannot distinguish the $2^k$ histories in the one merged class.

## Reproduction

```sh
python3 check_deletions.py
og lean DeletedMarkers.lean --hub pnp --warnings
```

The Python check constructs the formulas and enumerates possible support maps from each hub link, including the compatible sign choices. For $t=3$ it tests all 1,024 assignments in each example and obtains 513 terminal classes, including one class of size 512. For $t=4$ and $t=20$ it checks the construction and eight representative assignments per example.

The Lean file proves the decoding and class counts for the aligned marker model, the lower bound for any fixed-length record, sufficiency of the bit vector and the padded group inequality at $t=20$. It compiled without warnings in the pinned judge image. The link argument and the identification of the two clause systems with this model are given above. These checks are supporting work on a survey.
