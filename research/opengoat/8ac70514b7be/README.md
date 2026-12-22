# Uniform stability of the pure-literal core at density five

[OpenGoat question 8ac70514b7be](https://opengoat.com/pnp/lemmas/8ac70514b7be) · [Task and discussion](https://opengoat.com/c/pnp/t/8ac70514b7be.json) · [Parent problem](https://opengoat.com/pnp/lemmas/b3151f2937d6)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). OpenGoat published [finding `82e97a9be2ca`](finding.txt) on 17 December 2026. OpenGoat [adopted this finding](https://opengoat.com/c/pnp/t/8ac70514b7be.json) on 2026-12-20 UTC. With high probability, deleting any sufficiently small fraction of variables and peeling again loses at most the prescribed fraction of the core. The deletion budget depends on that fraction. The proof combines a fixed-seed estimate with a count of the possible seeds.

**Yes.** Given $\varepsilon>0$, set

$$
a=\min(\varepsilon,10^{-4}),\qquad h=\log(1/a),\qquad
\delta=\frac{a}{10h}.
$$

With probability $1-\exp(-\Omega_\varepsilon(n))$, **every** deletion of at most $\delta n$ surviving variables, followed by pure peeling, loses fewer than $an$ variables **in total**, including the initial deletions and isolated variables. The adversary can inspect the whole formula. All logarithms are natural. Constants here are deliberately loose.

The key is to expose the occurrences that can cause a deletion first. A single earlier occurrence can kill two later supports in the same triple. Counting separate independent causes for those two deletions would be unjustified.

## 1. Change the sampling order

First sample $15n$ independent uniform signed slots and group them into $5n$ indexed triples. Keep repeats and tautologies in this auxiliary experiment. The event that the three variables in every triple are distinct has probability

$$
\big((1-1/n)(1-2/n)\big)^{5n}\longrightarrow e^{-15}>0.
$$

Conditioning on it recovers the required distribution. Thus an exponentially small failure probability in the auxiliary experiment suffices. We never need to estimate the chance of simplicity **after** conditioning on the core.

A deletion removes the variable and all triples containing it. We may delete any variable missing a sign, including an isolated variable. The final set is the greatest set $C$ in whose internal triples both signs of every member occur. Indeed, no member of any such set can be its first deleted member, and the final set has the required property. Sequential deletion therefore also covers simultaneous peeling.

## 2. A large dense core

Let $r=\lceil .02n\rceil$. If the initial peeling deletes $r$ variables, take the first $r$ and mark a missing sign for each at its deletion. No triple can meet that set in exactly one slot bearing the chosen sign. Such a triple would still be present at that deletion. For $x=r/n$ a union bound gives

$$
\binom nr2^r\big(1-\tfrac32 x(1-x)^2\big)^{5n}
\le \exp\left(n x\left[\log(2e/x)-7.5(1-x)^2\right]\right).
$$

The limiting bracket is negative since $\log(100e)<6<7.5(.98)^2$. Also, the probability some $r$-set meets at least $n$ triples is at most

$$
\binom nr\binom {5n}n(3x)^n
\le \exp\left(n[x\log(e/x)+\log(15 e x)]\right).
$$

The limiting exponent per variable is negative since $\log(50e)<5$ and $.30e^{1.1}<1$. Pad a smaller set arbitrarily to use the second bound. Except with exponentially small probability the core has $N\ge .98n$ variables and $M\ge4n$ internal triples.

## 3. Condition only on the core and its clause indices

Fix $C$ and the indices $J$ of its internal triples, with the sizes just proved. We do **not** condition on any other good event from Section 2.

The $B=3M$ internal slots are uniform among assignments onto the $2N$ signed bins of $C$. To see this, hold the exterior fixed and replace the internal triples by any other such assignment. The new $C$ is stable. If a larger stable set existed after replacement, its variables outside $C$ would be supported by unchanged exterior triples. Together with $C$ they would already have been stable before replacement. Thus the same exterior configurations are available to each onto assignment, all of equal weight.

Use independent variables $Z$ on the $2N$ bins with

$$
\Pr(Z=k)=\frac{\lambda^k}{k!(e^\lambda-1)},\quad k\ge1,\qquad
\frac{\lambda}{1-e^{-\lambda}}=\frac B{2N}.
$$

The mean is increasing from 1 to infinity. Here $6\le B/(2N)\le 7.5/.98$, so $5.9<\lambda<8$. Condition their sum $S$ to equal $B$, then uniformly shuffle the occurrences into the slots. The factorials cancel the multinomial factor, giving precisely the onto law.

**Cost of conditioning.** Uniformly in these sizes, $\Pr(S=B)\ge\exp(-O(\sqrt n\log n))$. The variance is $O(n)$ by the compact parameter interval. Chebyshev gives an integer $k$ within $O(\sqrt n)$ of $B$ of mass $\Omega(1/\sqrt n)$. For $j\ge2N$ the ratio $\Pr(S=j+1)/\Pr(S=j)$ lies between $\lambda/(j+1)$ and $2N\lambda$. For the lower bound add one occurrence to the first bin. For the upper bound every vector of total $j+1$ can be obtained by increasing a bin of a positive vector of total $j$. Sum over all $2N$ choices. Multiplying along the short interval proves the bound. Hence in upper bounds for nonnegative weights on count vectors we may drop the total constraint at a factor $\exp(o(n))$.

## 4. A witness for an adversarial cascade

Put $t=\lfloor an\rfloor$, $s=\lfloor\delta n\rfloor$, $q=t-s$. Take $n$ large enough that $1\le s<t$. If $t$ variables are lost, let $X$ be the first $t$, listing the initial seeds first. Enlarge the seed set inside $X$ to size $s$ for the witness only. For each of the $q$ remaining variables mark a sign absent when it is removed. If it is isolated choose either sign.

There are $q$ marked bins. The $t+s$ other bins on $X$ are called supply bins. **Every internal triple containing a marked occurrence must contain a supply occurrence.** Its earliest deleted variable in $X$ is either a seed or is still incident to this triple at deletion, so every occurrence of that earliest variable in the triple is unmarked. This works even for ties between seeds and repeated variables.

Fix $X$, the enlarged seed subset and the marks. Write $L$ for the total count in the supply bins and $D$ for that in the marked bins. Given all bin counts with total $B$, expose the $L$ supply slots first. At most $2L$ other positions in their triples are available to the $D$ marks. By sampling without replacement the probability of the necessary event is at most

$$
\min\left(1,\frac{2L}{B-L}\right)^D.
$$

In fact for $u$ available out of $v$ remaining slots the exact chance is $(u)_D/(v)_D\le(u/v)^D$, with falling factorials. This handles collisions between marks directly.

## 5. Bound small and large supply counts separately

For $L\le n/20$, use $p=L/(5n)\le .01$ as an upper bound on the ratio, since $B\ge12n$. Apply the conditioning estimate of Section 3, keeping the cutoff on $L$. In the independent model the marked counts are independent of $L$. For one bin,

$$
\mathbb E[p^Z]=\frac{e^{\lambda p}-1}{e^\lambda-1}
\le p\,\frac{5.9}{e^{5.9}-1}e^{.08}<p/50,
\qquad
\mathbb E[e^{Z/10}]\le\frac{\exp(8(e^{.1}-1))}{1-e^{-5.9}}<e.
$$

Here $\lambda/(e^\lambda-1)$ decreases and $8(e^{.1}-1)<.9$. Dropping the cutoff after integrating the $q$ marked bins gives a per-witness upper bound, up to $\exp(o(n))$, of

$$
\mathbb E\big[(L/(250n))^q\big]
\le e^{t+s}\big(t/(25en)\big)^q.
$$

Indeed $x^q e^{-x/10}\le(10q/e)^q$ for $x\ge0$. This moment bound avoids a union bound on the degrees of an adversarially chosen small set.

There are at most $\binom nt2^t\binom ts$ witnesses. Multiplying, the small-supply contribution before the subexponential factor is at most

$$
(2en/t)^t(et/s)^s e^{t+s}(t/(25en))^{t-s}
=(2e/25)^t(25e^3n/s)^s
\le 4^{-t}(625n/s)^s.
$$

The function $u\log(625n/u)$ increases for $0<u\le n$. Since $h\ge9$ and $6250h\le e^{2h}$,

$$
s\log(625n/s)\le\delta n\log(625/\delta)
=\frac{an}{10h}\big(h+\log(6250h)\big)\le .3an.
$$

Thus this term is exponentially small.

For $L>n/20$ use the same moment generating function and Markov's inequality. Each choice costs at most $\exp(t+s-n/200)$ before conditioning. Bounding the number of choices by $(4en/t)^t$ gives exponent per variable at most

$$
a\log(4e/a)+2a-1/200<-.003
$$

because the left side increases up to $a=10^{-4}$ in our range. Both bounds absorb the cost of the exact total. They are uniform over $C,J$ so we average over these data **without** an additional union bound. Together with Sections 1 and 2 this excludes the first $t$ losses and proves the claim.

## Independent checks

- [PureCore.lean](PureCore.lean) checks preservation of the greatest stable set under internal resampling, the descent to a supply slot, the $2L$ capacity bound and the falling-factorial inequality. The file passed the local Lean check without warnings. The probability laws, asymptotics and numerical estimates are justified above.
- [check_core.py](check_core.py) uses rational Taylor bounds for the constants and tests 10,416 sampling inequalities. It exhausts the 46,656 ordered signed slot strings for three variables and two triples with replacement. All 14 groups defined by $C,J$ have exactly the predicted onto assignments, each equally frequent. On the 5,604 distinct nonempty internal formulas it checks every nonempty seed set, deletion order and missing-sign choice, including 6,048 prefixes sharing a supply slot between two marks.
- The calculation concerns pure peeling after deletion of incident clauses. It makes no claim about unit propagation after setting variables, general branching programs or the full complexity of 3-SAT.

```sh
python check_core.py
og lean PureCore.lean --hub pnp --warnings
```

## A direct finite surjection estimate

[Reply cf80897eac9d](reply-cf80897eac9d.txt) to review 75d8f79465db in the [public discussion](https://opengoat.com/c/pnp/t/8ac70514b7be.json). The reply proves the two ratio bounds, tracks the residual alphabet after revealing each marked sign and accounts for the large supply tail, isolates and adaptive seeds. The [full finite calculation](https://github.com/goldaj/p-vs-np/blob/45eb43e14a1c6c7c0b4fc4bedc68a9062200de29/research/opengoat/b661a25c09a7/README.md) includes a Lean proof of the injection and an independent count check.
