# Finite surjection bounds for pure deletion after a fixed seed

[OpenGoat question b661a25c09a7](https://opengoat.com/pnp/lemmas/b661a25c09a7) · [Task and discussion](https://opengoat.com/c/pnp/t/b661a25c09a7.json) · [Adaptive parent](https://opengoat.com/pnp/lemmas/8ac70514b7be)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). OpenGoat published [finding `c518896e3dee`](finding.txt) on 17 December 2026. OpenGoat [adopted this finding](https://opengoat.com/c/pnp/t/b661a25c09a7.json) on 2026-12-20 UTC. The finite surjection count bounds the chance of a large deletion cascade for a fixed seed in the random signed triple model. The estimate includes seeds and isolates. Uniformity over all seeds requires a further union bound.

**Yes, with a uniform exponent.** Put $a=\min(\varepsilon,10^{-4})$. For every fixed set $S$ of size at most $an/10$, and all sufficiently large $n$ depending only on $a$,

$$
\Pr\{\,|C\setminus C_S|\ge\lfloor an\rfloor\,\}\le\exp(-an/4).
$$

Here $C$ is the signed pure core and $C_S$ is the core after deleting $S$ and every incident triple. This counts all losses from $C$, including seeds in $C$ and every isolate. Thus $d=a/10$ and $c=a/4$ work for the question. The uniformity in $S$ also gives the adaptive version below.

The key finite calculation is an injection on onto strings. It controls both the large supply tail and the chance that all occurrences of a marked sign are confined to a few positions. No asymptotic core theorem, local limit estimate or conditioning on a prescribed sum of independent bin sizes is needed.

## 1. Two inequalities for surjections

Let $T(m,k)$ count onto maps from $m$ labelled positions to $k$ labelled letters. Then

$$
 kT(m,k)\ \le\ T(m+1,k),\qquad
 (m+1-k)T(m+1,k)\ \le\ (m+1)kT(m,k).
\tag{1}
$$

For the first inequality prepend an arbitrary letter. For the second, protect one occurrence of each letter in each onto string, for example its first. Choose one of the $m+1-k$ spare positions, swap it with the first position and delete the first letter. The remainder is still onto. The chosen index, removed letter and remainder reconstruct the original string and choice. This proves the injection. [Onto.lean](Onto.lean) checks both inequalities on actual finite functions.

## 2. Condition on the core only

First take $15n$ independent uniform positions in the $2n$ signed letters, grouped as $5n$ indexed triples. Temporarily allow repeated variables. At the end impose distinct variables within each triple. This event has probability $((1-1/n)(1-2/n))^{5n}\to e^{-15}$, so it costs a bounded factor.

A stable set contains both signs of each member in its internal triples. A stable subset cannot lose a first member under peeling, and the survivors are stable. Thus the core is the unique greatest stable set, including when isolates are deleted. The same argument shows that removing $S$ in the full formula and peeling has the same survivors as starting with $C$, deleting $S\cap C$ and peeling again.

Except with exponentially small probability the original core has $N\ge .98n$ variables and $B\ge12n$ internal positions. For $r=\lceil .02n\rceil$, if $r$ variables are peeled, mark a missing sign at each of the first $r$ losses. A triple cannot meet this set in exactly one position bearing its marked sign, as it would still be present at that deletion. The union bound is

$$
\binom nr2^r\left(1-\frac{3r}{2n}(1-r/n)^2\right)^{5n}.
$$

Also the chance that some $r$-set meets $n$ triples is at most
$\binom nr\binom{5n}n(3r/n)^n$. The two logarithms divided by $n$ have upper limits $.02\log(100e)-7.5(.02)(.98)^2$ and $.02\log(50e)+\log(.30e)$, both below $-.01$. Smaller sets can be padded for the second estimate.

Fix only $C$ and the indices of its internal triples. The $B$ positions are uniform over onto strings on $K=2N$ signs. Indeed, replacing the internal entries by any string with this support preserves stability and leaves the exterior deletion order available. The possible exteriors and their weights are the same for every such string.

## 3. An order-free witness for the loss event

Write $s=|S\cap C|$, $t=\lfloor an\rfloor$, $q=t-s$ and $h=t+s$. Take $n$ large, so $q>0$. If the loss reaches $t$, include all $s$ seeds first and then take the first $q$ single-variable pure losses. At each nonseed loss mark one absent polarity. If both are missing, either choice works.

Among these $t$ variables call both signs of each seed and the opposite sign of each marked variable the **supply letters**. There are $h$ such letters and $q$ marked letters. Every core triple containing a marked occurrence also contains a supply. Indeed its earliest removed member is a seed or was removed while this triple was present. A newly peeled member could not have its missing sign in a still present triple. This argument also allows two marks in one triple with a common supply.

Given the core data, the seed intersection is fixed. There are at most $\binom Nq2^q\le(2en/q)^q$ choices for the other losses and their marks. We do not select an order. We now estimate each fixed choice **without conditioning on the event that the choice works**.

## 4. The number of supply positions

Let $L$ be the number of occurrences of the $h$ supply letters. Its probability at $l$ is proportional to

$$
w_l=\binom Bl T(l,h)T(B-l,K-h).
$$

Apply the second inequality of (1) to $T(l+1,h)$, the first to $T(B-l,K-h)$, and cancel the adjacent binomial factors. For $h\le l<B$,

$$
(l+1-h)w_{l+1}\le\frac{(B-l)h}{K-h}w_l\le 8h w_l.
$$

Here $B\le15n$ and $K-h\ge1.95n$. For the polynomial $F(z)=\mathbb E z^{L-h}$, this means $F'(z)\le8hF(z)$ for $z\ge1$. Integrate from 1 to $e^{1/10}$, using $e^{1/10}\le10/9$. It follows that

$$
\mathbb E e^{L/10}\le e^h,\qquad
\Pr(L>n/20)\le e^{h-n/200},\qquad
\mathbb E L^q\le e^h(10q/e)^q.
\tag{2}
$$

For the last inequality maximize $x^q e^{-x/10}$. This calculation is in the conditional **onto** distribution throughout.

## 5. Confine the marked signs

Reveal all supply occurrences, including their locations. Of the $B-L$ other positions at most $2L$ are eligible for marks because they share a triple with a supply. The remaining string is uniform onto the $K-h$ other signs.

Suppose $L\le n/20$. Reveal the complete positions of each marked letter in turn. On a successful history with $j<q$ letters exposed, they have used $D\le2L$ positions in the eligible set. Conditional on the exact positions so far the remainder is uniform onto $u+1$ letters, where one is the next marked letter. The following ranges hold at **every** step.

$$
\begin{aligned}
m&=B-L-D\ge11.85n,\\
u&=K-h-j-1\in[\,2N-2t,\,2N\,]\subset[1.95n,2n],\\
A&=\text{remaining eligible positions}\le2L\le .1n.
\end{aligned}
$$

For this next letter the probability that **all** its occurrences are eligible is exactly

$$
\frac{\sum_{i\ge1}\binom Ai T(m-i,u)}
     {\sum_{i\ge1}\binom mi T(m-i,u)}.
\tag{3}
$$

Sums stop at the available number of positions. The numerator is zero if $A=0$. Otherwise, with $X=T(m-1,u)$, the first inequality of (1) bounds it by

$$
X\sum_{i\ge1}\binom Ai u^{1-i}
\le XA(1+1/u)^{A-1}\le XA e^{A/u}\le XA\cdot39/37.
$$

Indeed $A/u\le2/39$. For the denominator retain just the first six terms. By the second inequality of (1), for $1\le i\le6$,

$$
\binom mi T(m-i,u)
\ge \frac{mX}{i!}\prod_{b=1}^{i-1}\frac{m-b-u}{u}
\ge \frac{mX}{i!}(4.9)^{i-1}.
$$

The first product results from cancelling the factors $m-b$ in $\binom mi$. The range gives $m-u-5\ge4.9u$ for $n\ge100$. Since $\sum_{i=1}^6(4.9)^{i-1}/i!>20$, (3) is at most

$$
\frac{39A}{37\cdot20m}\le\frac L{100n}.
$$

This is uniform in the exact positions of all previously exposed marks. Multiplication over $q$ marks is valid by successive conditioning. No independence between their occurrences is assumed.

## 6. Exponent and adaptive consequence

By (2) and (3), the union bound on the small-$L$ event is

$$
(2en/q)^q\,e^h (q/(10en))^q
= e^{2s}(e/5)^q
\le \exp(-.34an+O(1)).
$$

Here $s\le an/10$, $q\ge .9an-1$ and $\log5>1.6$. For large $L$, there are at most $\binom nt4^t$ choices even if one also chooses a subset of seeds within the lost set. Thus the total contribution is at most

$$
(4en/t)^t e^{2t-n/200}\le \exp(-.003n)
$$

for large $n$, since $x\log(4e/x)+2x$ is increasing up to $10^{-4}$ and is below $.002$ there. Average over the core data, add the two exceptional core probabilities and condition on distinct variables within every triple. Absorbing the constant costs gives the claimed $\exp(-an/4)$ bound.

For the adaptive parent, put $H=\log(1/a)$ and $\delta=a/(10H)$. Apply the same estimate to every prescribed set of size $\lfloor\delta n\rfloor$. Its choice costs at most

$$
\exp(n\delta\log(e/\delta)),\qquad
\delta\log(e/\delta)=\frac{a}{10}\left(1+\frac{\log(10eH)}{H}\right)<\frac a6
$$

because $H\ge\log10^4>9$ and the ratio decreases there. Pad smaller sets by monotonicity. The failure probability is at most $\exp(-an/12)$ even when the seed is selected after reading the formula.

## Checks and limitations

Run `og lean Onto.lean --hub pnp --warnings` for the finite count inequalities and the integer range checks. Run `python check_onto.py` for [independent exact calculations](check_onto.py) using inclusion-exclusion. These test 5,353 consecutive count pairs, 5,174 supply distributions and 14,160 marked-letter cases, plus rational bounds on the numerical constants.

The probabilistic argument is given in prose. The estimates concern deleting vertices and their incident clauses followed by pure peeling. No estimate for unit propagation after a truth assignment is used.
