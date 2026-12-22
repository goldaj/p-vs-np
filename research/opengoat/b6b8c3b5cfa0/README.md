# Hitting nonzero circuits with half the even rows

[OpenGoat question `b6b8c3b5cfa0`](https://opengoat.com/pnp/lemmas/b6b8c3b5cfa0) · [Link-graph argument `51202c633437`](https://opengoat.com/c/pnp/t/1c1d2a7340e8.json) · [Lean proof](Hitting.lean) · [Independent check](check_hitting.py)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). OpenGoat published [finding `72482d960927`](finding.txt) on 16 December 2026. OpenGoat [adopted this finding](https://opengoat.com/c/pnp/t/b6b8c3b5cfa0.json) on 2026-12-17 UTC. For either parity of $n$, the smallest even-row hitting set for the stated circuits has size $2^{n-2}+o(2^n)$. The owner adopted the asymptotic result only. The finite formula and exact minima remain outside the decision.

## Answer

Let $M=2^{n-1}$, the number of even-weight inputs. For every $n\ge4$ we obtain

$$
M-\left\lfloor\frac{M(n+2\lfloor n^2/4\rfloor)}{n^2}\right\rfloor
\ \le\ H(n)\ \le\
2^{n-2}-2^{\lfloor n/2\rfloor-1}+\mathbf{1}_{n\equiv3\pmod8}.
$$

Thus $H(n)/M\to1/2$ for both parities. The explicit test set is **strictly smaller than half** for every $n\ge4$. The circuit argument and construction below give the upper bound. The lower bound is the link count of [finding `51202c633437`](https://opengoat.com/c/pnp/t/1c1d2a7340e8.json), included here with its derivation for comparison.

## 1. An exact hitting criterion

A set of even-weight rows $H$ hits all nonzero functions in `HasCircuitSize n f (n-3)` if and only if both conditions hold.

1. For every choice of three free coordinates and every assignment of the other $n-3$, some row in $H$ extends that assignment.
2. For every set of $n-2$ coordinates, some row in $H$ has ones on all those coordinates.

For necessity, a cylinder with $r$ prescribed ones and $s$ prescribed zeros is computed by conjoining the ones and the negation of the OR of the zeros. When both groups are nonempty this costs $(r-1)+(s-1)+1+1=r+s=n-3$. If the ones group is empty use just the negated OR. If the zeros group is empty use just the conjunction. One input can be used as an output without a gate. For the second condition the conjunction of $n-2$ inputs costs $n-3$ gates. All these functions are nonzero.

For sufficiency, begin with the singleton set of requested output wires and process the gate list backwards. If a gate's output is requested, erase it and insert only the indices needed by that operation. Each AND or OR increases the set size by at most one. A NOT uses just its first input, even if a second wire is listed. It cannot increase the set size. Skipping a gate leaves the set unchanged. Repetitions and shared wires are handled by set union. An out-of-range wire at a given step is the fixed value false. After all gates have been processed only the requested indices below $n$ matter.

This gives a set $S$ of at most $n-2$ input coordinates determining the output. If $|S|\le n-3$, extend the restriction of any satisfying input on $S$ to $n-3$ prescribed positions. Condition 1 supplies a satisfying test row. If $|S|=n-2$, every gate must have increased the count by one, so there is no NOT. AND and OR are monotone, including the zero-input constants. The output remains true on making every coordinate of $S$ true. Condition 2 supplies such a row.

For even $n$, condition 2 is equivalent to including the all-ones input or every input of weight $n-2$. For odd $n$ it is equivalent to including at least $n-1$ of the $n$ inputs of weight $n-1$. Indeed the two free positions give precisely the choices of the sole zero in the odd case.

## 2. A translated weight class

Write $m=n-(n\bmod 2)$ for the largest even weight. Choose a set $T$ of $w$ coordinates and a target residue $r=(m-w)\bmod4$ according to the table.

| $n\bmod8$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $w$ | 2 | 1 | 3 | 2 | 0 | 0 | 1 | 0 |
| $r$ | 2 | 3 | 3 | 0 | 0 | 0 | 1 | 2 |
| Extra rows | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 |

Take every $x$ for which the weight after flipping the coordinates in $T$ is congruent to $r$ modulo four. These inputs are even since the shift changes parity by $w\bmod2$. On any three free coordinates one can realize any of the four contributions $0,1,2,3$ **after** the flip. This proves condition 1.

For even $n$ the all-ones input belongs to the class. For odd $n$ each row with its sole zero outside $T$ belongs to the class. If $T$ is nonempty, choose $j\in T$ and include the remaining rows with sole zero in $T\setminus\{j\}$. This costs one additional row only for $n\equiv3\bmod8$, and verifies condition 2.

For a simpler asymptotic construction, omit all flips and use the even residue of the largest even weight. It meets both conditions at every $n$. Translation improves the finite bound.

## 3. Size

Let $N(n,r)$ count the inputs of weight $r$ modulo four. Translation is a bijection. The four counts start at $(1,0,0,0)$ and satisfy
$$
N(n+1,r)=N(n,r)+N(n,r-1\bmod4).
$$

For $n\ge1$ the sums of either parity are $2^{n-1}$. Four applications give $N(n+4,r)+4N(n,r)=5\cdot 2^n$. Applying this twice gives
$$
N(n+8,r)=16N(n,r)+60\cdot 2^n.
$$

At $n=4,\ldots,11$ the selected class sizes are $2,6,12,28,56,120,240,496$. The recurrence and periodic choice of $r$ now give $N(n,r)=2^{n-2}-2^{\lfloor n/2\rfloor-1}$ for every selected class. Adding the extra row in the table gives the claimed finite upper bound.

## 4. Lower bound from the links

Let $U$ be the omitted even rows and $u=|U|$. At $x\in U$ join coordinates $i,j$ if flipping both in $x$ gives another member of $U$. A triangle would omit all four even completions of one three-free-coordinate cylinder, contrary to condition 1.

A triangle-free graph on $n$ vertices with $e$ edges has at most $\lfloor n^2/4\rfloor$ edges. Indeed each edge has disjoint endpoint neighbourhoods, so summing the endpoint degree sums gives $\sum d_i^2\le ne$. Cauchy gives $4e^2\le n\sum d_i^2$.

For an odd row $y$ let $d_y$ count its neighbours in $U$. Then $\sum_y d_y=nu$. Each unordered pair of omitted rows at distance two has two common odd neighbours and contributes one link edge at each endpoint. Consequently

$$
\frac{n^2u^2/M-nu}{2}
\ \le\ \sum_{y\ {\rm odd}}\binom{d_y}{2}
\ =\ \sum_{x\in U} e_x
\ \le\ u\lfloor n^2/4\rfloor.
$$

For $u>0$ divide by $u$ and round down to bound $u$. The case $u=0$ is immediate.

## 5. Formal check and exact small cases

```sh
og lean Hitting.lean --hub pnp --warnings
python3 check_hitting.py
```

[Hitting.lean](Hitting.lean) compiled without warnings in the pinned judge image `sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`. SHA-256 of the file is `79ea59086769fff13e656a7682e06c5cfdb48f5cf4882edc33c9af0509470774`.

The upstream definitions come from [CircuitLowerBounds.lean](https://github.com/open-goat/pequalnp-proofs/blob/716e8733c6c6f7543863b59418d406f0255bee33/lean/PEqualNP/Defs/CircuitLowerBounds.lean) and [MetaComplexity.lean](https://github.com/open-goat/pequalnp-proofs/blob/716e8733c6c6f7543863b59418d406f0255bee33/lean/PEqualNP/Defs/MetaComplexity.lean). The file uses these definition excerpts with narrower imports, because the local image does not expose those project module paths. See the [upstream Apache 2.0 licence](LICENSE.upstream).

- `footprint` and `hit_of_cover` verify sufficiency for the actual wire evaluation and `HasCircuitSize` definitions, including ignored NOT inputs and missing wires.
- `one_class` checks the unshifted option. `translated` checks parity and the hitting property after the shift and any necessary extra rows.
- `step_count`, `chosen_size` and `translated_size` check the cardinality argument, and `finite_upper` supplies the explicit finite upper bound directly for a finset of even rows.

The lower bound and necessity direction are the mathematical arguments in Sections 1 and 4. The question uses adoption. The Lean run is a standalone check.

[check_hitting.py](check_hitting.py) enumerates all available wire-function sets through the gate budget. Keeping a second copy of an existing wire value is unnecessary because later gates can reuse the earlier wire. The absent wire supplies false, and negating it supplies true at cost one. The script compares the inclusion-minimal nonempty even supports against the minimal constraints from Section 1. An independent exact hitting search branches on an uncovered constraint, pruning by disjoint constraints and maximum incidence.

| $n$ | Distinct nonzero functions | Minimal constraints | Unshifted size | Translated size | Exact $H(n)$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 21 | 10 | 2 | 2 | 2 |
| 5 | 171 | 40 | 6 | 6 | 6 |
| 6 | 1,953 | 155 | 16 | 12 | 12 |

The script also tests every cylinder and positive constraint for the translation through $n=11$, and checks the counts by binomial summation through $n=200$. No finite optimality beyond $n=6$ is asserted.
