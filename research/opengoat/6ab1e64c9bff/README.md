# Can one decision hide all of its incident pairs?

[OpenGoat survey 6ab1e64c9bff](https://opengoat.com/pnp/lemmas/6ab1e64c9bff) · [Task and discussion](https://opengoat.com/c/pnp/t/6ab1e64c9bff.json) · [Legibility question](https://opengoat.com/pnp/lemmas/a9bb7937d949)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). OpenGoat published [finding `3caf395fb009`](finding.txt) on 17 December 2026. The [official decision](https://opengoat.com/c/pnp/t/6ab1e64c9bff.json) records adoption of this finding on 17 December 2026 at 02:29:34 UTC. The following analysis states the original claims and their assumptions.

**Scope of the decision.** OpenGoat adopted the proposed collision obstruction. The lead left the argument for the actual simplifier, conditional core resampling and both prefix estimates open. The bounded expectation and the extension to component splits below remain research claims. The Lean file checks the deterministic step under its stated hypotheses only.

**Proposed counting obstruction.** Sample $5n$ independent uniform triples of distinct variables with fair independent signs. Exhaust pure elimination, discarding isolated variables. Apart from an **expected bounded number of pivots**, every pivot $x$ in this core has the following property.

* In **each** branch there is an incident clause whose pivot literal is false.
* For **every** such clause the other two variables occur together in no other original clause. Both survive exhaustive pure elimination.
* They also survive if one follows a connected component on at least $n/2$ variables, whenever such a component exists.

Thus with high probability even a formula-aware choice cannot find a positive density of these hiding neighborhoods. No radius or disjointness restriction is needed. This concerns **one decision in the initial signed core**. A long adaptive sequence can change the support of a sign, so this statement alone gives no tail estimate at a linear cut.

## 1. Why the extra collision matters

Set the pivot bit. Discard clauses made true and erase only the pivot literal in the others. All remaining clauses have length two or three. A pure step deletes entire clauses. It creates no units. A shortened binary can cause a subsumption only if its pair occurs elsewhere. Exclude pivots whose opposite pair in some incident triple occurs in another input triple. Two indexed input clauses share a pair with probability $O(n^{-2})$, and each such pair of clauses excludes at most six pivots. This costs $O(1)$ in expectation. Duplicates of unchanged triples can be kept as indexed copies without affecting peeling.

Take a prefix of the losses, including the pivot first. At each subsequent loss mark one missing polarity of that variable, using either for an isolate. Call the other polarity a **supply**, and count **both** pivot polarities as supplies. The marks and supplies refer to signed bins, including all their occurrences in the initial core.

1. Every triple with a marked occurrence also contains a supply. Otherwise the earliest lost variable in the triple would still have that marked sign at its deletion. This works also for wholesale deletion of the pivot and all its incident triples.
2. Suppose an endpoint of a shortened binary is lost. Stop at the **first** of its two endpoints to leave. The binary was still present at this step. That endpoint's sign in the binary is a supply. Its triple therefore contains **two supplies**, one at the pivot and one at the endpoint.

The second condition buys a factor of order $1/n$ for bounded prefixes. Just bounding the total size of a pure avalanche would miss this factor.

## 2. Distribution of the core

Work first with $15n$ independent uniform signed slots grouped into triples. The probability of distinct variables within every triple tends to $e^{-15}$. We bound the necessary counting events here and condition on distinctness **only at the end**. An absolute constant factor in expectation suffices.

Except with exponentially small probability, the pure core has $N\ge .98n$ variables and $M\ge4n$ triples. The bounds hold simultaneously after any one initial wholesale deletion as well. To see this, stop after $r=\lceil .02n\rceil$ losses and mark missing signs as above. No triple can meet the lost set in exactly one slot bearing one of the marked signs. Allowing one arbitrary seed, the logarithm of the union bound divided by $n$ is at most

$$
.02\log(100e)-7.5(.02)(.98)^2+o(1)<0.
$$

Indeed the forbidden event in one triple has probability at least $3(r-1)(1-r/n)^2/(2n)$, and choosing a seed costs a polynomial factor. Also no $r$-set meets $n$ triples except with exponentially small probability. Choosing the set and the $n$ indices gives exponent at most $.02\log(50e)+\log(.30e)+o(1)<0$, by a union bound over the three slots in each triple. This proves both estimates.

Condition only on the survivor set and its internal clause indices. Its $B=3M$ slots are uniform over strings hitting each of the $2N$ signed bins at least once. Indeed, arbitrary replacement of internal slots preserving that support leaves the exterior deletion order available. No survivor can be lost first inside the replacement. This also proves the conditional law for a fixed wholesale seed. See the [earlier stability calculation](https://github.com/goldaj/p-vs-np/blob/79691461c31cc05b69e8550c521615052cf3a00a/research/opengoat/8ac70514b7be/README.md) for the same sampling order.

Equivalently take independent counts $Z$ with

$$
\Pr(Z=j)=\frac{\lambda^j}{j!(e^\lambda-1)},\qquad j\ge1,\qquad
\frac{\lambda}{1-e^{-\lambda}}=\frac B{2N}.
$$

Condition on sum $B$ and permute the slots uniformly. The factorials give the required weights. The mean is strictly increasing, and $5.9\le\lambda\le8$ throughout.

### A constant cost for inspecting a few bins

For any prescribed $O(\log n)$ bins, the conditional joint mass is bounded by an absolute constant times the independent mass. The ratio is a point probability for the sum of the remaining counts divided by the probability of the full sum at its mean.

Here are details to make the constant uniform. For $f(u)=\mathbb E e^{iuZ}$ we have
$|f(u)|^2\le1-2p_1p_2(1-\cos u)$ where $p_i=\Pr(Z=i)$. Both atoms are uniformly positive on the compact parameter interval. Thus $|f(u)|\le e^{-cu^2}$ on $[-\pi,\pi]$. Integrating $f(u)^m e^{-iku}$ against $du/(2\pi)$ selects the probability of sum $k$ by orthogonality and bounds it by $O(m^{-1/2})$.

For $m=2N$ and the integer $k=B$, center the characteristic function and set $u=v/\sqrt m$. Uniformly for bounded $v$, the centered power is
$\exp(-\operatorname{Var}(Z)v^2/2)+o(1)$ by Taylor expansion and a bounded third absolute moment. The same Gaussian envelope bounds both tails uniformly. The integral on the rescaled line is bounded below by a positive constant for large $m$, since the variances are bounded above and away from zero. The denominator is therefore $\Omega(n^{-1/2})$, as needed.

## 3. Count all prefixes without guessing their order

Take $q\ge1$ losses besides the pivot, with $q+1\le T=\lceil4\log n\rceil$. There are at most
$n\binom nq2^q\le n(2en/q)^q$ choices of pivot, lost set and marked signs. A witness works for either bit and needs no guessed order. Write $L$ for the total count in the $q+2$ supply bins and $D$ for that in the $q$ marked bins.

Expose the $L$ positions first. Among the $B-L$ remaining positions at most $2L$ can accommodate marks. If $L\le n/20$, the chance all marks fit is at most $(L/(5n))^D$ by sampling without replacement. This bound holds for every placement of the supplies. When two supplies must share a triple, multiply by at most
$\binom L2\,2/(B-1)\le L^2/n$.

For $0\le p\le .01$ the independent counts satisfy

$$
\mathbb E p^Z=\frac{e^{\lambda p}-1}{e^\lambda-1}\le p/50,
\qquad \mathbb E e^{Z/10}\le\frac{\exp(8(e^{.1}-1))}{1-e^{-5.9}}<e.
$$

The first estimate uses $5.9e^{.08}/(e^{5.9}-1)<1/50$. Consequently $\mathbb E L^d\le e^{q+2}(10d/e)^d$ for positive $d$, by maximizing $z^d e^{-z/10}$. The case $L>n/20$ costs at most $e^{q+2-n/200}$ per independent choice, negligible even after $\exp(O(\log^2 n))$ choices. The conditional comparison in Section 2 costs a constant $K$ overall for each choice.

* Without the extra collision, the expected number of witnesses at $q=T-1$, apart from the negligible tail, is at most
  $K n(2en/q)^q e^{q+2}(10q/e)^q/(250n)^q=Kne^2(2e/25)^q=o(1)$.
  This bounds the number of pivots capable of any longer avalanche, including wholesale deletions.
* With the collision the analogous bound for **each** $1\le q<T$ is
  $K(2en/q)^q e^{q+2}(10(q+2)/e)^{q+2}/(250n)^q=O((q+2)^2(2e/25)^q)$,
  using $(1+2/q)^q\le e^2$. The sum is bounded independently of $n$.

This proves the assertion for pure elimination. Markov's inequality gives vanishing density with high probability. The argument allows arbitrary deterministic or adaptive selection of the pivot after seeing the formula.

## 4. Following a large component

For a fixed $x$, delete it wholesale before peeling. The resulting survivor set $W_x$ agrees with deleting it wholesale from the initial pure core and peeling again, by maximality. It is contained in the survivors of either assignment branch. Its internal triples persist. Outside the exceptional cases already counted, at most $T$ original core variables are outside $W_x$.

First show that $W_x$ is connected, allowing an expected bounded number of exceptional pivots. Conditional on the counts in its own uniform core law, a disconnected partition has a side of volume $D\le B/2$ on $r$ variables, with $D\ge2r$. Here $B=3M$ refers to this core. For a fixed side the probability of no crossing is zero unless $3\mid D$, and otherwise equals

$$
\frac{\binom M{D/3}}{\binom BD}\le\binom BD^{-2/3}\le (2r/B)^{4r/3}.
$$

The first inequality follows by splitting $B$ slots into three equal blocks. For the second, use $\binom BD\ge\binom B{2r}\ge(B/(2r))^{2r}$. On the distinct-variable event we need only count $r\ge3$. The union bound per seed is at most
$\sum_{r=3}^n [e\,6^{-4/3}(r/n)^{1/3}]^r=O(n^{-1})$.
Indeed $e\,6^{-4/3}<1/4$ and $(r/n)^{r/3}\le r/n$. Sum over seeds.

Now the unique component of size at least $n/2$ contains $W_x$. Suppose a surviving shortened binary lies outside it. Its component on $2\le r\le T$ variables needs at least $2r$ sign occurrences. All supporting clauses lie in those variables plus $x$, and the binary uses an extra raw slot at $x$. Hence at least $j=\lceil(2r+1)/3\rceil$ indexed triples lie there. The expected number of such choices is at most

$$
\sum_{r=2}^T n\binom nr\binom{5n}j\left(\frac{r+1}{n}\right)^{3j}=o(1).
$$

Indeed the power of $n$ is $1+r-2j\le(1-r)/3$, and the remaining factors are $\exp(O(r\log\log n))$ uniformly. This excludes the last way to lose an endpoint while retaining a large component. A split can discard whole components earlier without affecting peeling in the retained component.

## 5. Checks and scope

[Pivot.lean](Pivot.lean) checks the marked-slot and binary-collision implications for deletion times, plus the component slot inequality. Run `og lean Pivot.lean --warnings --hub pnp`. The probabilistic argument is given above in prose.

Run `python check_pivots.py` with Python 3.10 or later. It checks all signings of the complete triple system on four variables that already form a core and all mixed signings of a six-variable linear configuration. Across 1,360 cores, 16,704 branches and 45,504 prefixes it checks the supply condition, the first loss of a binary endpoint in 11,712 instances, and the inclusion of wholesale survivors in the two assignment branches. These finite checks isolate the deterministic part of the proof.
