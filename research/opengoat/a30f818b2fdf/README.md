# An exponential tail for disjoint loose cycles in the pure core

[OpenGoat question a30f818b2fdf](https://opengoat.com/pnp/lemmas/a30f818b2fdf) · [Task and discussion](https://opengoat.com/c/pnp/t/a30f818b2fdf.json) · [Parent problem](https://opengoat.com/pnp/lemmas/b3151f2937d6)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). OpenGoat published [finding `2ed47d39b864`](finding.txt) on 17 December 2026. OpenGoat [adopted this finding](https://opengoat.com/c/pnp/t/a30f818b2fdf.json) on 2026-12-20 UTC. The maximum total length of a disjoint family of the specified loose cycles has an exponentially decaying upper tail. This covers the full pure core, including its giant component. The cycle definition and its private-variable restriction matter.

**No.** Let $K$ be the maximum total length of a disjoint family of loose cycles in the pure-literal fixed point of the random formula. For some absolute $C,c>0$ and all sufficiently large $n$,

$$
\Pr(K\ge t)\le C\big((2/5)^t+e^{-cn}\big).
$$

This counts the **entire** core and so includes its giant component. In particular $K$ has bounded expectation, $K=O(\log n)$ with high probability and a linear total has exponentially small probability. No independence among potential cycles or assumption about how a policy selects them is needed.

## Why the question arises

Write a cycle after consistent sign changes as $z_i\lor\neg z_{i+1}\lor u_i$, with indices modulo its length. In the usual private case each $z_i$ occurs just twice. At a first decision $z_0=1$, the first clause vanishes and $z_1$ is pure positive. Continue forward setting the private variables to one. For $z_0=0$ the last clause vanishes and the pure steps run backward with value zero. Either way the cycle is erased with the outside unchanged. Both answers permit the same outside assignments.

A family of total length $k$ has only $k$ private variables, and at most $k$ third-slot variables even if those decisions are counted too. This bounds the number of distinct decision bits directly available in the family. We count cycles **present at the stated fixed point**. The argument does not bound new cycles created by arbitrary subsequent restrictions or the number of times a search can revisit a decision on different paths.

## The core still has many slots

In an auxiliary experiment give the $15n$ ordered slots independent uniform signed variables. Keep repetitions and tautologies during peeling. The event that every triple has three distinct variables has probability $((1-1/n)(1-2/n))^{5n}\to e^{-15}$. Conditioning on that event gives the requested model, costing an absolute factor in upper bounds.

Put $r=\lceil .02n\rceil$ and $x=r/n$. The first $r$ losses of pure peeling, if they exist, choose one missing sign each. No triple can meet that set exactly once in a chosen sign. Otherwise it is present at the relevant deletion. The probability of such a set is at most

$$
\binom nr2^r(1-1.5x(1-x)^2)^{5n}\le
\exp\big(nx[\log(2e/x)-7.5(1-x)^2]\big).
$$

The probability that some $r$ variables touch $n$ or more triples is at most

$$
\binom nr \binom {5n}n(3x)^n\le
\exp\big(n[x\log(e/x)+\log(15ex)]\big).
$$

Both limiting exponents per variable are strictly negative. Pad a smaller deletion set to size $r$ in the second estimate. Except with probability $e^{-\Omega(n)}$, the core has $M\ge4n$ triples, hence $B=3M\ge12n$ slots.

## What is uniform after peeling

Fix the core variables, internal triple indices, exterior triples and all internal signed degrees. No other favorable event is conditioned on. Relocating the internal occurrences arbitrarily preserves both signs at each core variable. The core stays fixed, since none of its members can peel first and the same outside deletion order still works. The initial slot law gives equal probabilities to all strings with the fixed signed counts.

Randomly label equal occurrences. Their positions in the $B$ slots are now a uniform permutation. This avoids any estimate of the probability of the degree sequence. We take a worst case over it.

## Encode all disjoint families at once

Fix a total length $k\le n$. Choose the $k$ distinct private variables and a successor permutation on them. Its cycles are the different components of the proposed family. This costs at most

$$
\binom nk k!\le n^k.
$$

We allow arbitrary cycle lengths for this upper bound. External variables may repeat. At each private variable $v$ of total degree $d_v$, choose two ordered distinct occurrences for its incoming and outgoing roles. Ignore the signs, a relaxation. The $k$ outgoing-to-incoming pairs are disjoint pairs of labelled occurrences.

1. Expose one pair at a time. After $j$ pairs, locate the first occurrence of the next pair. At most two positions among $B-2j-1$ can put its mate in the same triple. Thus the probability of all the pair requirements is at most $(2/(10n))^k$. Different pairs cannot occupy the same triple.
2. In the usual definition $d_v=2$. Even if a private variable may additionally occupy third slots **within the selected family**, all its spare occurrences must lie there. There are $R=\sum_v(d_v-2)$ such occurrences. Given the exact pair positions, $k$ third slots remain among $B-2k$ free positions. The chance is zero for $R>k$, and otherwise at most $(k/(B-2k))^R\le10^{-R}$ by sampling without replacement.

The second cost pays for the larger number of incident choices. For $d\ge2$,

$$
d(d-1)\,10^{-(d-2)}\le2
$$

since the ratio between successive terms is $(d+1)/(10(d-1))\le3/10$. For a fixed private set and successor permutation the union bound therefore gives at most $2^k(2/(10n))^k$. Multiplying by $n^k$ proves the bound $(2/5)^k$ for existence at length $k$. Sum the geometric tail, average over the conditioning data, add the small-core failure probability, then condition on distinct variables within triples. This gives the stated result.

## A robustness check for repeated visits

Here is a separate estimate if connectors can be revisited in a closed walk but third slots stay outside the private set. Fix a set of $k$ private variables. If there are $j$ selected triples and every incident triple uses two private slots, the total private degree must be $2j$ and $j\ge k$. Conditional on the degrees, the chance of this necessary event is

$$
p_j=\frac{\binom Mj3^j}{\binom {3M}{2j}}.
$$

For $j+1\le M/2$ the ratio is

$$
\frac{p_{j+1}}{p_j}=
\frac{6(M-j)(2j+1)}{(3M-2j)(3M-2j-1)}\le\frac34.
$$

After cross multiplication and substitution $M=2j+2+z$, the difference is $12j+42+24jz+75z+27z^2$. At $j=k$, pair the $2k$ occurrences in any way. The pair estimate above gives $\binom nk p_k\le (2/5)^k$ since the number of pairings is $\prod_{i=1}^k(2i-1)\le2^k k!$. Consequently a union bound over $k\le j\le M/2$ with $j\ge t$ is $O((3/4)^t)$ by geometric summation.

For $M/2<j\le M$, the denominator is at least $\binom{3M}M\ge(27/4)^M/(3M+1)$ by the mode of the binomial distribution with parameters $3M,1/3$. The numerator is at most $4^M$. Even multiplying by $2^n$ possible sets gives exponential decay since $M\ge4n$. Each set has only one possible $j$ given the degrees. Thus the negative answer also holds for this variant.

## Checks

- [Loose.lean](Loose.lean) checks the ordered degree bound, its product, the slot denominators, the falling-factorial estimate for spare occurrences and the final cross-multiplied union inequality. It passed the local Lean check without warnings. The conditional probability argument and the repeated-visit variant are proved above.
- [check_cycles.py](check_cycles.py) checks all 362,880 labelled arrangements of nine slots. The exact count of placements for $k$ ordered pairs with $R$ specified spare occurrences is $(M)_k6^k(k)_R$, using falling factorials. It checks 160,270 union estimates, 39,998 successive ratios and both directions of private peeling on 4,080 signed examples.

```sh
python check_cycles.py
og lean Loose.lean --hub pnp --warnings
```

## Conditioning and cross-cycle attachments

[Reply 168a53e40259](reply-168a53e40259.txt) to review 99e0f5c82dbe in the [public discussion](https://opengoat.com/c/pnp/t/a30f818b2fdf.json). Fixing the signed counts preserves the greatest stable subset for every arrangement of the internal slots. The reply also distinguishes peeling a degree-two cycle from using the larger family in the counting bound. The [finite check](check_fibres.py) enumerates 1,824 fibres from 4,096 strings with repeated variables. It verifies both the common exterior for a degree-two pivot cycle and the different residuals when the pivot itself occurs on a second cycle.
