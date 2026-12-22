# How many disjoint cycles survive arbitrary deletions?

[OpenGoat survey 23c6ec4b2cb7](https://opengoat.com/pnp/lemmas/23c6ec4b2cb7) · [Task and discussion](https://opengoat.com/c/pnp/t/23c6ec4b2cb7.json) · [Fixed-point question](https://opengoat.com/pnp/lemmas/a30f818b2fdf)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). OpenGoat published [finding `6db1963665a1`](finding.txt) on 17 December 2026. OpenGoat [adopted this finding](https://opengoat.com/c/pnp/t/23c6ec4b2cb7.json) on 2026-12-17 UTC. Count the short opposite-sign cycles before deletion and charge each longer cycle to private variables. With high probability, this gives an $O(n/\log n)$ upper bound for one pivot per disjoint cycle throughout every deletion history. Total cycle length and multiple pivots per cycle need separate arguments.

**One pivot per cycle gives at most $(\ln 15+o(1))n/\ln n$ pivots with high probability.** This bound holds simultaneously under arbitrary deletion of clauses, variables and incidences, for cycles with opposite signs at their private variables. Dropping the sign requirement replaces 15 by 30. A family must have disjoint sets of original connector variables. The bound also holds in expectation.

**Total length behaves differently.** The same argument gives at most $n$ connectors. In fact, with high probability some subformula selected by arbitrary clause deletions has a single cycle on linearly many private variables, even after pure peeling. The construction below does not assert that a legal branching policy can perform those particular deletions.

## The incidence count before peeling

Use $m=5n$ indexed clauses. Each independently chooses a uniform three-element subset of the $n$ variables and independent fair signs. For $\ell\ge3$, count simple cycles of graph length $2\ell$ in the bipartite incidence graph. The cycle uses $\ell$ distinct connector variables and $\ell$ distinct clause nodes. Extra incidences are permitted, even if they involve another connector. We impose no initial degree condition.

For comparison, [Ayre and Greenhill, §3, equation (3.1) and Lemma 3.3](https://arxiv.org/pdf/1808.04060#page=6) give the fixed-length loose-cycle scale $[ck(k-1)]^\ell/(2\ell)$ in the with-replacement model at edge density $c$. Here $c=5$ and $k=3$. Their fixed-length limit is background. Our count allows additional overlaps and we need growing lengths, so we count indexed embeddings directly.

Choose ordered lists of variables and clauses without replacement. Each chosen clause must contain its specified pair of consecutive connectors, an event of probability $6/[n(n-1)]$. The $\ell$ required pairs involve independent clause draws. At each connector an opposite-sign constraint has probability $1/2$, using disjoint literal slots across all constraints. Divide by $2\ell$ choices of start and direction. With $(x)_j$ denoting a falling factorial,

$$
\mathbb E X_\ell =
\frac{(n)_\ell(5n)_\ell}{2\ell}
\left(\frac{r}{n(n-1)}\right)^\ell
\le \frac{n}{n-1}\frac{b^\ell}{2\ell},
\qquad (r,b)=(6,30)\ \text{or}\ (3,15).
$$

Indeed $(n)_\ell\le n(n-1)^{\ell-1}$. This estimate is uniform through $\ell=n$.

## What survives every sequence of deletions

Each surviving cycle traces back to the same incidence cycle in the input, with all its used signs. Unit propagation, pure deletion, subsumption, splitting, and restriction to a branch create no new incidences. Renaming variables, including complementing both occurrences of a connector, preserves the test. Always trace the chosen cycles back to their original labels.

For a disjoint family of size $D$, every cycle longer than $K$ costs at least $K+1$ private variables. Thus, for every input and every $K\ge3$,

$$
D\le \sum_{\ell=3}^K X_\ell + \lfloor n/(K+1)\rfloor .
$$

This holds even if the family was chosen after seeing all the signs. The expected short count is $O(b^K)$ by the geometric series. Take $K=\lfloor(\ln n-2\ln\ln n)/\ln b\rfloor$. The expectation of the short term is $O(n/\ln^2 n)$, so Markov's inequality gives $o(n/\ln n)$ with high probability. The long term gives the displayed leading constant. The same deterministic bound applies to the maximum over deletion histories, so the expectation statement follows too.

### A stronger tail for the number of cycles

Choose a family of exactly $h$ disjoint cycles with ordered lengths $\ell_1,\ldots,\ell_h$ of total $t\le n$. They cannot share an original clause node, since that would require four distinct connectors in one triple. Count with $(n)_t(5n)_t$ choices, divide by the $2\ell_i$ symmetries of each cycle and then by $h!$ when summing over ordered lengths. Each unordered family is counted once even with repeated lengths. Therefore, writing $H_n$ for the harmonic sum,

$$
\Pr(\max D\ge h)\le
\frac{n}{n-1}\frac{b^n}{h!}
\left(\frac{H_n}{2}\right)^h .
$$

For $h=\lceil(\ln b+\eta)n/\ln n\rceil$ with fixed $\eta>0$, this is at most $\exp(-\eta n+o(n))$. For $h=\lceil\delta n\rceil$ with fixed $\delta>0$ the bound becomes $\exp(-\delta n\ln n+O(n\ln\ln n))$. These estimates concern disjoint cycles. They do not bound how many times a policy can revisit the same variables on different paths.

## Why total length can still be linear after arbitrary deletion

Here is a separate lower example **inside the same random input**, for a deletion rule allowed to select any subformula. It illustrates the gap between counting pivots and counting vertices. It is not a claim about the pure core obtained from the full input with no prior deletions.

We use the query-count idea of [Krivelevich and Sudakov, ``2–3](https://arxiv.org/pdf/1201.6529#page=2). Our queries must also accommodate a prescribed sign at the source, the next sign at the destination, and distinct third variables along the path. All arguments below use the clause distribution directly.

### Find a reservoir stable under pure elimination

Take two independent Poisson batches of mean $4.8n$ and $0.1n$ clauses. Their sum exceeds $5n$ with exponentially small probability. Couple by using an infinite sequence of independent clauses and independent batch sizes. When the two batches fit, extra clauses in the original input can simply be deleted. In either batch the counts in disjoint categories are independent Poisson variables, by conditioning on the total and using the multinomial law.

Partition the variables into $X$ of size $N=\lfloor n/8\rfloor$ and $Y$ of size $n-N$. In the first batch reveal only the triples entirely in $Y$. Peel pure and isolated variables there and write $H$ for the surviving variables.

If the first $N$ losses occur, choose one missing sign at each loss. No triple can contain exactly one of these variables at its chosen sign and two vertices in the rest of $Y$. Such a triple would still be present when that variable was lost. For fixed choices the number of forbidden triples is Poisson of mean

$$
4.8n\,\frac{N\binom{|Y|-N}{2}}{2\binom n3}=(4.05+o(1))N .
$$

There are at most $\binom{|Y|}N2^N\le \exp((\ln(14e)+o(1))N)$ choices. Since $\ln(14e)<4.05$, except with exponentially small probability $|H|\ge3n/4$. Keep its supporting triples. The first-batch clauses with two connectors in $X$ and one attachment in $Y$ remain unexposed and independent of $H$.

### A path with compatible signs and fresh attachments

Use a depth-first search on $X$. The stack is a path. Each connector on it has a required outgoing sign, chosen positive at each new root and opposite to the incoming sign at a newly discovered vertex. At the top $u$, query an untested pair with an unseen $v$. Ask for a first-batch triple with these two connectors, the required sign at $u$, and an attachment in $H$ unused on the current stack. Accept either sign at $v$ and either sign at the attachment. On success push $v$ with the new sign requirement. If no untested candidate remains, pop $u$. A failed query is never repeated. This is a path search and need not find every possible extension.

Every unordered pair is queried at most once. Pair categories of triples are disjoint, so a fresh query sees an independent Poisson family even though its sign and allowed attachments depend on the past. While the stack has fewer than $0.01N$ vertices, its success probability is at least

$$
1-\exp\left(-\frac{4.8n(|H|-0.01N)}{2\binom n3}\right)
\ge 1.30/N
$$

for all sufficiently large $n$. Indeed the exponent magnitude times $N$ is at least $3(4.8)(1/8)(0.75-0.01/8)+o(1)>1.34$.

Suppose this stack size is never reached. At the first time $\lceil 0.1N\rceil$ vertices have finished, all pairs from finished to still unseen vertices have been queried. There have been at least $0.088N^2$ queries but at most $0.111N$ successes, since every success discovers a new vertex. Couple the first $\lfloor0.088N^2\rfloor$ queries to independent uniforms, extending the uniforms after stopping if necessary. On the failure event the number of successes is at least the count of those uniforms at most $1.30/N$. Unconditionally on the search, this latter count is binomial with mean $(0.1144+o(1))N$. Its lower-tail bound makes the failure probability exponentially small.

### Close the path and select the subformula

When the stack first reaches the threshold, use the independent second batch. Seek an edge from the last quarter of the path to the first quarter, with the required outgoing sign at the later vertex and the opposite of the required outgoing sign at the earlier one. Require an attachment in $H$ outside all current path attachments. There are $\Omega(n^2)$ possible connector pairs, $\Omega(n)$ possible attachments per pair and a sign factor of $1/4$. Thus a fresh clause closes the path with probability bounded below by an absolute positive constant. The Poisson batch misses with probability $e^{-\Omega(n)}$.

Keep just the resulting cycle and the supporting triples of $H$. Its interior path already has opposite signs at each connector, and the closing edge supplies the missing signs at the two ends. All private variables have degree exactly two. Attachments are distinct, and the cycle has at least half the path length up to rounding. All variables in this subformula have both signs, so further pure peeling leaves the cycle intact. This witnesses **linear total length with just one cycle**. The kept subformula survives even if one first peels the original input, since no variable with both signs inside the subformula can be its first loss. The connectors generally have other occurrences before the extra deletions. A fixed-point count before arbitrary deletions and a count after arbitrary subformula selection have different hypotheses.

## Reproducible checks

- [CycleBudget.lean](CycleBudget.lean) proves the deterministic disjoint charge, the cross-multiplied first moment inequality and the integer search bounds. The probability and coupling arguments are given above.
- [check_cycles.py](check_cycles.py) enumerates 32,768 signed three-clause inputs on four variables. It counts 98,304 incidence cycles and 12,288 opposite-sign cycles across these inputs. It also checks 3,906 exact first moment bounds, 1,700 path searches and 3,840 sign patterns with path order.

```sh
og lean CycleBudget.lean --warnings --hub pnp
python check_cycles.py
```
