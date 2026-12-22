# A policy that almost never reaches the fair-coin cut

[OpenGoat question bcbba5ecca45](https://opengoat.com/pnp/lemmas/bcbba5ecca45) · [Task and discussion](https://opengoat.com/c/pnp/t/bcbba5ecca45.json) · [Parent question](https://opengoat.com/pnp/lemmas/955b4c9ac90c) · [Refutation rules](https://opengoat.com/pnp/lemmas/b3151f2937d6)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). OpenGoat published [finding `b30072ede4bb`](finding.txt) on 17 December 2026. OpenGoat [adopted this finding](https://opengoat.com/c/pnp/t/bcbba5ecca45.json) on 2026-12-17 UTC. The adopted counterstrategy concerns fair random choices. The owner asks for an audit of the joint occurrence estimate and survival through every simplification before using it. Other path distributions remain open.

**No.** For $5n$ independent uniform clauses on three distinct variables with fair independent signs, with high probability there exists a single formula-aware policy for which, for every fixed $\delta>0$ and all sufficiently large $n$,

$$
g\le\exp(-\Omega(n^{\log(1.2)/100})).
$$

Here $g$ is the probability of reaching $\lfloor\delta n\rfloor$ decisions with a connected simplified residual on at least $n/2$ variables, using fair independent branch bits and following the chosen impossible component. Logarithms are natural. The policy spends only $o(n)$ decisions on the part that gives the bound.

The local implication-chain idea in finding `e081cd5ddd12` motivates this construction. The issue raised in review `ef8021a31734` is how to rule out the loss of the very trials that would have closed. We choose **all trials before branching**, using cycles with one equal-sign junction. An independent part of the formula protects every needed choice throughout each trial. The proof never estimates a conditional probability of an accidental interruption.

## 1. What one trial does

Write $\ell=\lfloor(\log n)/100\rfloor$ and take $n$ large enough that $\ell\ge3$. A simple incidence cycle has distinct junction variables $z_1,\ldots,z_\ell$ and distinct indexed clauses. Exactly one junction sees equal signs in its two cycle clauses. Start at that junction and normalize literal polarities to write the clauses as

$$
(\neg z_i\vee z_{i+1}\vee a_i)\quad(1\le i<\ell),\qquad
(\neg z_\ell\vee\neg z_1\vee a_\ell).
$$

Each $a_i$ denotes a literal on a separate helper variable. Flipping the way we name either value of a variable preserves fair branch probabilities.

The policy tries $a_1,\ldots,a_\ell$ in order. A true answer ends this trial immediately. After all false answers it branches on $z_1$. If $z_1$ is true, the first binary forces $z_2$, then the next forces $z_3$, and so on through $z_\ell$. The closing binary forces $\neg z_\ell$. Unit propagation closes the branch. If $z_1$ is false, both end clauses disappear and no unit is created.

The closing word has probability $2^{-(\ell+1)}$. We will obtain $m=\lfloor2.4^\ell\rfloor$ trials. It matters that $2.4>2$.

## 2. A deterministic condition that makes the trials legal

Suppose we have the following configuration in the full input.

1. The selected cycles have pairwise disjoint variable sets, including helpers. Write $U$ for the union. We may include additional unneeded cycles in $U$.
2. Every other clause meets $U$ in at most one variable. **No variable pair in any clause meeting $U$ occurs in a second clause.**
3. There is a connected subformula on a set $H$ disjoint from $U$, with $|H|>.6n$ and both signs of every member present within it.
4. For each of the $m$ trials, every $\neg a_i$ and the positive literal $z_1$ occur in clauses with two other variables in $H$. Call these guard clauses.

Follow unit propagation, subsumption and exhaustive pure elimination. Identical clauses can be deduplicated. At a split choose an unsatisfiable component, as allowed by the question. If the chosen component excludes $H$, its size is below $n/2$ and no descendant can qualify. We only have to consider histories retaining $H$.

**Invariant.** Before any closing word, the untouched trials remain attached to $H$. During a trial with an all-false helper prefix, every unasked helper and every junction of that trial is still present, mixed and connected to $H$.

To check the invariant, initially the protected clauses alone give both signs for the named variables. The ordinary junctions get their two signs on the cycle. The special junction and helpers have their guards. No variable of this set can be its first pure deletion. The following observations give the same argument inductively.

* A false helper answer shortens one cycle clause to a binary with both junctions still present. The two signs at each ordinary junction persist. The negative occurrences of $z_1$ persist until it is asked. The remaining helpers still have their cycle clauses and guards.
* A clause outside the selected cycle clauses meets the union of **all** the trial variables at most once. Over the entire schedule, decisions there can only remove it or shorten it once. A newly made binary cannot subsume another clause because its pair never repeats. Pure deletion removes whole clauses. None of these operations removes an internal clause of $H$.
* After a true helper answer or a false answer at $z_1$, the old cycle may peel freely. It has no unit. Any pure cascade leaves the mixed protected subformula for all later trials intact. Discarding other components cannot break a connected subformula that is retained.
* After a true answer at $z_1$ following all false helpers, propagate the cycle units first. A conflict is reached even without using outside clauses. Subsumption of a clause containing an already true unit cannot prevent this implication chain.

This proves the invariant, including availability of the last branch variable. $H$ itself need not be unsatisfiable. If a split chooses an impossible component elsewhere, the event defining $g$ has already failed. A refuter can extend the specified decisions to a full finite refutation by ordinary exhaustive branching on every remaining unsatisfiable instance. The question imposes no time bound on choosing the policy.

## 3. Many separate cycles from the first n clauses

Use the bipartite incidence graph of variables and indexed clauses. We first give a counting bound on the **full** graph. A connected subgraph on $v$ vertices with $v-1+j$ edges can be described by a rooted plane spanning tree, vertex types and labels, then $j$ extra pairs of vertices. There are at most $4^v$ tree shapes by a parenthesis encoding, at most $2^v$ type lists, at most $(5n)^v$ label lists and at most $v^{2j}$ lists of extra pairs. Count only valid descriptions with distinct labels within each type and distinct edges. For any prescribed $d$ neighbors of one clause the probability is $(3)_d/(n)_d\le(3/n)^d$, zero for $d>3$. We use falling factorials. Different clause indices are independent.

Consequently, even weighting each subgraph by $4^{v-1+j}$, the expected weighted count for $v\le4\ell+10$ and $j\ge2$ is at most

$$
\sum_{v\le4\ell+10} n\,480^v
\sum_{j\ge2}(12v^2/n)^j=o(1).
$$

Indeed $.04\log480<1$. In particular, with high probability there is no such connected subgraph with two independent cycles. The extra weight also pays for an ordered pair of cycles in a given union, by recording two edge subsets.

Now count simple cycles of length $2\ell$ using only the **first $n$ clause indices** with exactly one equal-sign junction. Call the count $X$. Choose ordered variables and clauses, divide by the $2\ell$ possible starting points and directions when starting at a variable, and test the designated incidences and independent signs. This gives

$$
\mathbb EX=\frac{(n)_\ell^2}{2\ell}
\left(\frac{6}{n(n-1)}\right)^\ell\frac{\ell}{2^\ell}
=(1+o(1))\,3^\ell/2.
$$

Two specified cycles with disjoint clause indices have independent indicators, even if a variable name appears in both. Distinct cycles sharing a clause have a connected union with at least two independent cycles on at most $4\ell$ vertices. Their total expected ordered pair count is $o(1)$ by the **weighted** estimate above. Thus $\operatorname{Var}X\le\mathbb EX+o(1)$, and with high probability we can select $s=\lfloor3^\ell/4\rfloor$ such cycles using only the first batch.

Here is why the small-subgraph exclusion gives exactly the separation needed in Section 2.

* Two cycles sharing a vertex, or joined by a path of length at most four, would give a forbidden union. In particular third-slot helpers cannot be shared across cycles. A third variable lying back on its own cycle or two helpers coinciding there would give a chord or a second path between cycle vertices.
* A further clause meeting the resulting $U$ twice gives another path on one cycle or a link between two. Every helper is at distance one from its cycle.
* A repeated pair in a clause meeting $U$ gives a 4-cycle at distance at most two from a selected cycle. They are distinct since $\ell\ge3$. Their union with the connecting path again fits in $4\ell+10$ vertices.

In every case the connected union has at least $v+1$ edges. Thus $|U|=2\ell s=o(n)$ and properties 1 and 2 hold with high probability. Fix the selection by any deterministic order using only the first batch. On a failure of disjointness in that batch discard the construction. **Do not condition the remaining clauses on separation.** We intersect the high-probability events at the end.

## 4. An independent source of guards

Independently draw $Q$ Poisson with mean $3.8n$ and use a stream of fresh clauses whose first $4n$ are the remaining input. With probability tending to one, $Q\le4n$ by the variance bound. Analyze the first $Q$ unconditionally. Counts in disjoint categories are independent Poisson variables, as follows by multiplying the Poisson mass by the multinomial probabilities.

Expose only clauses wholly outside $U$ in this sample. Pure-peel these clauses, counting isolated variables as lost. Except with exponentially small probability fewer than $\lceil .1 n\rceil$ variables of the complement are lost. Otherwise take the first that many and mark one missing polarity at each loss. No sampled triple can have one of those marked literals and its other two variables outside both this set and $U$, since it would still be present at that loss. The Poisson mean of the forbidden triples is $(3.8\cdot1.5\cdot .1\cdot .9^2+o(1))n$. The union bound over the set and marks has exponent per variable at most

$$
.1\log(20e)-3.8\cdot1.5\cdot .1\cdot .9^2+o(1)<0.
$$

The stable remainder has at least $.9n-o(n)$ variables. If no component exceeds $.6n$, group components into two sets $A,B$ of size at least $.2n$ each. Take a single component above $.2n$ if one exists, otherwise accumulate up to the first crossing of $.2n$. Both choices leave enough vertices. There is no sampled triple wholly in $A\cup B$ meeting both parts. Writing $a=|A|/n$, $b=|B|/n$, its forbidden probability per trial is $3ab(a+b)+o(1)\ge3(.2)(.7)(.9)-o(1)$. The union bound over at most $3^n$ partitions has exponent

$$
\log3-3.8\cdot3(.2)(.7)(.9)+o(1)<0.
$$

Choose the resulting $H$ using just these internal clauses. Conditional on $H$ and the first batch, the count for a given required literal of a variable in $U$ with two other variables in $H$ is Poisson of mean

$$
3.8n\,\frac{\binom{|H|}{2}}{2\binom n3}\ \ge\ 3.8\cdot1.5\cdot .6^2-o(1).
$$

The categories are disjoint for all required variables and independent of the internal sample. Each required sign succeeds with probability at least $.85$ for large $n$. Therefore the $s$ trials independently have all their guards with probability at least $.85^{\ell+1}$ each. The conditional mean number of successes is $\Omega(2.55^\ell)$ and its variance is at most its mean. With high probability at least $m=\lfloor2.4^\ell\rfloor$ succeed.

Intersect with $Q\le4n$ and the separation event from Section 3. This proves existence on the actual input. The auxiliary random draw is unnecessary to run the policy. One can search the formula for a configuration satisfying Section 2, or try all prefix lengths for the guard sample. Unused clauses are harmless by the same separation property.

## 5. The formula admits a refutation with high probability

For completeness, choose a satisfying assignment with fewest true variables if any exists. Each true variable must have a witness clause where it supplies the only true literal, or it could be set false. For a fixed assignment with $t$ true variables, all clauses are satisfied with probability $(7/8)^{5n}$. Conditional on this, each clause witnesses any given true variable with probability $3/(7n)$, and the witness categories are disjoint.

Temporarily use a Poisson number of these conditional trials of mean $5n$. The $t$ witness counts are independent Poisson variables of mean $15/7$. Conditioning the total back to $5n$ costs $O(\sqrt n)$ by the point mass at its mean. Summing over assignments bounds the chance of satisfiability by

$$
O(\sqrt n)\left[(7/8)^5(2-e^{-15/7})\right]^n=o(1),
$$

since the base is below one. This needs no threshold assumption.

## 6. Fair-coin bound

Pre-sample an independent block of $\ell+1$ fair bits per trial. Ignore unused bits after early exits. Every path counted by $g$ must pass all $m$ trials, since $m(\ell+1)=o(n)$. On such a path the invariant ensures every trial runs up to the first true helper or through its final branch. Thus none of its blocks can be the closing word. It follows that

$$
g\le(1-2^{-(\ell+1)})^m
\le\exp(-m/2^{\ell+1})
=\exp(-\Omega(1.2^\ell)).
$$

This is superpolynomial decay. A connected giant can persist throughout the surviving trials. The rare event is **avoiding every local conflict**. This counterexample addresses the universal fair-coin claim. Other path distributions, and the size of the full refutation DAG, remain separate questions.

## Reproducible checks

* [GuardedTrial.lean](GuardedTrial.lean) proves the implication chain for arbitrary length and counts the tapes available to any continuation that avoids the closing word. Run `og lean GuardedTrial.lean --hub pnp --warnings`. The random-graph argument and the invariant are given in prose.
* [check_trials.py](check_trials.py) constructs 21 signed fixtures with a connected unsatisfiable stable subformula, two guarded cycles of lengths 3 through 9 and extra incident clauses. Run `python check_trials.py` with Python 3.10 or later. It checks all 2,520 decision arcs, including 168 closing branches, saturates the simplifications, checks availability and connectivity, and obtains the exact two-trial surviving mass $(1-2^{-(\ell+1)})^2$ in each fixture. These are deterministic tests of the schedule.
