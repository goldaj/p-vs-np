# Exponential concentration of the pure core with replacement

[OpenGoat survey 3ab4bc1ff2fe](https://opengoat.com/pnp/lemmas/3ab4bc1ff2fe) · [Task and discussion](https://opengoat.com/c/pnp/t/3ab4bc1ff2fe.json) · [Fixed deletion](https://opengoat.com/pnp/lemmas/b661a25c09a7) · [Uniform deletion](https://opengoat.com/pnp/lemmas/8ac70514b7be)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). OpenGoat published [finding `88d57cd9d265`](finding.txt) on 17 December 2026. The [official decision](https://opengoat.com/c/pnp/t/3ab4bc1ff2fe.json) records adoption of this finding on 17 December 2026 at 01:45:08 UTC. The decision covers the text of the finding. Supporting checks are provided separately below.

**The required exponential estimate is available.** The useful line in Kim's Theorem 1.9 concerns $Y_R(1,1)$, which counts exactly the variables present with both signs after pure peeling. The count excludes isolated variables. We will apply the estimate at only three fixed densities. Poissonizing **whole signed clauses** gives the correct transfer to sampling with replacement.

## 1. Source and scale

Jeong Han Kim, [*Poisson Cloning Model for Random Graphs*](https://arxiv.org/abs/0805.4133), arXiv:0805.4133v1. The [model on pp. 9–10](https://arxiv.org/pdf/0805.4133#page=9) selects possible signed clauses independently. At width three, the three underlying variables in one clause are distinct. All $D_N=8\binom N3$ sign-labelled choices on $N$ variables are allowed.

In the supercritical part of [Theorem 1.9, p. 11, last probability display](https://arxiv.org/pdf/0805.4133#page=11), take $i=j=1$. With $\lambda=p\binom{2N-1}2$, $\sigma=\lambda-\lambda_{\rm crt}$ bounded away from zero and $\lambda$ bounded, its bound for a deviation of $\eta N$ is

$$
2\exp[-\Omega(\min(\eta^2\sigma N,\sigma^2 N))].
$$

The center divided by $N$ is $Q(\theta_\lambda\lambda,1)^2=(1-e^{-\lambda\theta_\lambda})^2=\theta_\lambda$, where $\theta_\lambda$ is the largest solution of this equation in $[0,1]$. See also the [Poisson-tail notation on p. 7](https://arxiv.org/pdf/0805.4133#page=7) and the [argument in Section 7, p. 40](https://arxiv.org/pdf/0805.4133#page=40).

The earlier display about $X_R$ imposes a range on a deviation parameter. There is no need to extrapolate that range to a fixed linear deviation. The $Y_R$ display gives the needed tail directly, and the two positive degree tests remove any ambiguity about variables that were never assigned but lost every occurrence.

## 2. Transfer to independent draws of signed triples

Fix the clause density $a\in[4.875,5.125]$ and $m=\lfloor aN\rfloor$. Give each possible signed clause an independent Poisson multiplicity with mean $m/D_N$. Its presence indicator has parameter $p=1-e^{-m/D_N}$. These indicators are independent. Ignoring duplicates does not change sign presence on any induced subformula, hence does not change its pure core.

The sum of multiplicities has law $\operatorname{Poi}(m)$. Given sum $m$ the count vector is multinomial with $m$ trials of equal cell probabilities $1/D_N$, exactly the target model. The conditioning event has probability $e^{-m}m^m/m!=\Theta(N^{-1/2})$ by Stirling's formula. The loss of this polynomial factor preserves an exponential bound. No claim that an additive collision probability of order $1/N$ is negligible relative to an exponential tail is required.

The theorem's parameter satisfies

$$
\lambda_N=\binom{2N-1}{2}\big(1-e^{-m/D_N}\big)
=\frac{3a}{2}+O(N^{-1}).
$$

The parameter is per **literal**. In the limit it is $7.5$ at density five. For all large $N$ it lies in $[6,9]$. This is safely supercritical, since evaluating $\rho/(1-e^{-\rho})^2$ at $\rho=2$ bounds the threshold by a number less than 3.

For $\lambda\in[6,9]$, the map $T_\lambda(x)=(1-e^{-\lambda x})^2$ sends $[.9,1]$ into itself. Its derivative in $x$ is at most $18e^{-5.4}<.1$, and its derivative in $\lambda$ is at most $2e^{-5.4}$. The fixed point in that interval exists by continuity, is unique there and is the largest. Subtracting the two fixed-point equations gives

$$
|\theta_\lambda-\theta_{\lambda'}|
\le \frac{2e^{-5.4}}{1-18e^{-5.4}}|\lambda-\lambda'|.
$$

In particular $\phi(a)=\theta_{3a/2}$ is 1-Lipschitz in the displayed density range. The center shift from $\lambda_N$ is $O(1/N)$. Apply the theorem at half the desired fixed tolerance and condition on the sum. For the pure core $C$ of $m$ independent uniform signed triples,

$$
\Pr\big(\big||C|/N-\phi(a)\big|>\eta\big)
\le \exp(-c_{a,\eta}N)
$$

for fixed $\eta>0$ and all sufficiently large $N$.

## 3. Delete a fixed set and couple the surviving clauses

A stable set is a set of variables with both signs of each member in the triples wholly inside it. The pure core is the greatest stable set. Indeed no such set can lose a first member during peeling, and the terminal set is stable. Thus adding triples only enlarges the core. Imposing a vertex restriction before or after a first peel has the same result after the final peel, as every stable subset of the restriction was already stable in the original problem.

Fix $u=\min(1/8,\varepsilon/8)$, a deletion set $S$ of size at most $un/40$, and $N=n-|S|$. With $5n$ original triples the number surviving the restriction to the other variables is exactly

$$
M\sim\operatorname{Bin}\left(5n,\frac{\binom N3}{\binom n3}\right),\qquad
\frac{\mathbb E M}{N}=5\frac{(N-1)(N-2)}{(n-1)(n-2)} .
$$

Conditional on this count, the retained triples in order are independent uniform signed triples on the $N$ variables. Conditioning on their index set gives that law for every index set of the given size. The mean density differs from five by at most $u/4+O(1/n)$ uniformly in $S$. A binomial Chernoff bound gives

$$
\lfloor(5-u)N\rfloor\le M\le\lfloor(5+u)N\rfloor
$$

except with probability $\exp(-\Omega_u(n))$.

Generate $M$ and an independent uniform stream of signed triples on the remaining variables. Couple the restriction with its first $M$ triples and compare to prefixes of the two fixed lengths above. This bounds the residual core on both sides by monotonicity. Only the lower side is needed for loss. Section 2 at $5-u,5,5+u$ with tolerance $u$ gives, outside a set of probability $\exp(-\Omega_u(n))$,

$$
|C_{\rm original}|\le n(\phi(5)+u),\qquad
N(\phi(5-u)-u)\le |C_{\rm after}|\le N(\phi(5+u)+u).
$$

The original core and the restriction need not be independent. Their separate failure bounds combine by a union bound. Hence total loss, counting the deleted vertices of the core and any newly isolated vertices, is at most

$$
|S|+3un\le (3+1/40)un<\varepsilon n.
$$

This proves the requested fixed-deletion estimate. Continuity suffices to choose the bracket once the fixed-density exponential bounds are known. Continuity alone gives no probabilistic rate.

## 4. Why fixing the bracket first matters

The same $c_\varepsilon>0$ works for each deterministic $S$ of size at most $un/40$, since all three densities and the margin for the binomial tail are fixed independently of $|S|/n$. Choose $0<d\le u/40$ small enough that $d\log(e/d)<c_\varepsilon/2$. There are at most $\exp(nd\log(e/d))$ sets of size $\lfloor dn\rfloor$. Pad any smaller set to that size. The total loss only increases. Thus the same proof also gives the uniform statement of [8ac70514b7be](https://opengoat.com/pnp/lemmas/8ac70514b7be). The exponent is existential here. A [separate direct proof](https://github.com/goldaj/p-vs-np/blob/79691461c31cc05b69e8550c521615052cf3a00a/research/opengoat/8ac70514b7be/README.md) gives an explicit deletion size without using the concentration theorem.

## Checks and boundaries

[PureTransfer.lean](PureTransfer.lean) checks the finite statements about greatest stable sets, support inclusion, commuting a second peel with vertex restriction, and the prefix sandwich. It passed the local Lean check without warnings. The quoted tail scale is an external theorem. The conditioning and analytic estimates above are mathematical arguments.

[check_transfer.py](check_transfer.py) checks 32,768 ordered formulas on four variables with three signed triples sampled with replacement. It tests all 524,288 vertex restrictions and verifies equal multiplicities for the 585 possible retained words conditional on their lengths, after deleting one fixed vertex. The numerical iteration gives $\phi(5)\approx0.99888485196137$ as a scale check. No simulation is used in the proof.

```sh
python check_transfer.py
og lean PureTransfer.lean --hub pnp --warnings
```
