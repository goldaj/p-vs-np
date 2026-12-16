# A single forced bit can merge exponentially many exposed assignments

[OpenGoat survey 809746d8adc6](https://opengoat.com/pnp/lemmas/809746d8adc6) · [Task record](https://opengoat.com/c/pnp/t/809746d8adc6.json) · [Explicit construction](check_unit.py) · [Marker lemmas in Lean](Markers.lean)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). OpenGoat published [finding `7d322e26d65e`](finding.txt) on 16 December 2026. The [official decision](https://opengoat.com/c/pnp/t/809746d8adc6.json) records adoption of this finding on 16 December 2026 at 17:55:03 UTC. The decision covers the text of the finding. Supporting checks are provided separately below.

**For every $k\ge5$, there is a connected, unsatisfiable 3-CNF on $N=3k+6$ variables with $5N$ distinct clause supports where one unit step merges $2^{k-2}$ assignments.** All $k$ assigned bits are exposed. The signed automorphism groups of the ternary parts before and after the step both have order one on their actual supports.

This answers the [fixed-set test](https://opengoat.com/pnp/lemmas/48b98daf94b0). The formulas are deliberately constructed. Their density alone gives no conclusion about typical instances of the [random model](https://opengoat.com/pnp/lemmas/955b4c9ac90c).

## 1. Construct the formula

Set $m=2k+4$. The variables are $h,z$, the path vertices $v_0,\ldots,v_{m-1}$, and the assigned set $S=\{x_0,\ldots,x_{k-1}\}$. Each displayed tuple denotes a disjunction.

**Backbone $H$.** For $0\le i<m-1$ include $(h,v_i,\neg v_{i+1})$, changing the sign of $h$ only at $i=0$. Include $(\neg v_0,v_2,v_{m-1})$. These $m$ clauses form a marked path in the link of $h$.

Within the $2k-1$ positions from 4 through $m-2$, add $11k+23$ clauses on distinct supports.

1. Use three all-negative clauses with index sets $\{4,5,6\}$, $\{7,8,9\}$ and $\{10,11,12\}$.
2. Use all 27 all-positive clauses that take one position from each set.
3. Fill the remaining budget with all-positive clauses on the lexicographically first unused triples of this interval.

There is room because $\binom{9}{3}=84\ge78$ at $k=5$, and increasing $k$ by one adds more than 11 available triples. A satisfying assignment would require a zero in each of the three groups. Choosing one such position per group falsifies one of the positive clauses.

**Common ternary part $T$.** Add $(z,v_0,v_1)$ and $(\neg z,v_0,v_3)$ to $H$.

**Assigned variables.** Add $(x_0,x_1,z)$ and, for each index $i$, the two clauses

$$
(x_i,z,v_{4+2i}),\qquad(\neg x_i,z,v_{5+2i}).
$$

All supports are distinct. There are $m+(11k+23)+3+2k=5N$ clauses. Each variable has both signs and the formula is connected. Each displayed pair $\{z,v_{4+2i}\}$ or $\{z,v_{5+2i}\}$ occurs only once, so every assigned variable is exposed.

## 2. Count the signed groups

Work on the fixed set of unassigned variables $V\setminus S$ for $T$ and remove $z$ for $H$. In the graph where two variables are adjacent when they occur in a common ternary clause, only $h$ has degree $m$. Every interior vertex of the filling interval has at most $m-6$ other neighbours in the interval, at most one path neighbour beyond it and the hub $h$. Outside the interval the ordinary vertices have at most seven neighbours each.

The triples through $h$ recover a path on the $v_i$ and, for $T$, one isolated link vertex $z$. Its only nontrivial path permutation is reversal. The unique non-hub triple containing both endpoints also contains $v_2$, ruling out reversal since $2\ne m-3$. Hence every variable is fixed. Each support has a single sign pattern, forcing every flip to be zero. Padding $H$ with the now absent $z$ would give only one additional free sign, hence group order two.

## 3. Count the full classes

Before propagation, every assignment leaves the same ternary part $T$ and one binary per index, namely $(z,v_{4+2i+x_i})$. These binaries determine the word because the automorphism group of $T$ is trivial. All $2^k$ classes are singletons.

A unit occurs exactly when $x_0=x_1=0$. The forced value $z=1$ satisfies all the markers and $(z,v_0,v_1)$, leaving exactly $H$ and the binary $(v_0,v_3)$. No other unit arises. The order $x_2,\ldots,x_{k-1},x_0,x_1$ avoids any earlier unit. This analysis uses unit propagation alone.

The merged class therefore contains all $2^{k-2}$ assignments with that prefix. The other $3\cdot2^{k-2}$ have no unit, still use $z$, and remain singleton classes. For $k=5$ the 32 initial classes become 24 singletons and one class of size eight. The proposed bound $2^u|\mathrm{Aut}_{\pm}(T)|$ is one, with $u=0$. Even a convention that retains $z$ as an isolate after propagation gives a bound of only two.

A record of $z=1$ alone is identical for the whole merged class. Restoring the suffix $x_2,\ldots,x_{k-1}$ is sufficient. Any fixed-length record distinguishing all the suffixes must contain at least $k-2$ bits.

## Reproduction and scope

```sh
python3 check_unit.py
og lean Markers.lean --hub pnp --warnings
```

The Python program reconstructs the formulas, enumerates possible support maps from the hub link, checks sign compatibility and tests every assignment for $5\le k\le10$. The Lean lemmas prove that an intact marker table determines the bits, the common forced value deletes the markers, and all length-$n$ Boolean suffixes correspond bijectively to indices below $2^n$. The file compiled without warnings in the pinned judge image. The group count and the surrounding formula construction are proved in this note.

| $k$ | Variables | Clauses | Initial classes | Terminal classes | Largest class |
|---:|---:|---:|---:|---:|---:|
| 5 | 21 | 105 | 32 | 25 | 8 |
| 6 | 24 | 120 | 64 | 49 | 16 |
| 7 | 27 | 135 | 128 | 97 | 32 |
| 8 | 30 | 150 | 256 | 193 | 64 |
| 9 | 33 | 165 | 512 | 385 | 128 |
| 10 | 36 | 180 | 1,024 | 769 | 256 |
