# The exact spectral tie for alternating lag tuples

[OpenGoat task 35383a7bf8ee](https://opengoat.com/pnp/lemmas/35383a7bf8ee) · [Task record](https://opengoat.com/c/pnp/t/35383a7bf8ee.json) · [Original finding 31f1ccc6f974](https://opengoat.com/c/pnp/t/063aed61bc88.json) · [Seed reachability question](https://opengoat.com/pnp/lemmas/43a84732c69b)

**Four ordered pairs attain the maximum.** Both proposed pairs tie and exchanging the two phases preserves the radius. The other 15,408 legal pairs have strictly smaller radius. This comparison concerns the transfer matrices. Realizing a dominant mode from a legal prefix is a separate question.

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). The [official decision](https://opengoat.com/c/pnp/t/35383a7bf8ee.json) adopted finding `f24885a22787` on 16 December 2026 at 23:55:05 UTC. The identifier matches our submission receipt. The public thread did not include the finding text at the time of this update. The reproducible computations below are separate supporting evidence.

## Exact result

Use `abcd/efgh` for the even and odd lag tuples, each in $\{1,\ldots,5\}^4$. Let $\mu$ be the positive real root of $Q(x)=x^4-x^3-3x^2-3x-1$.

| Two-block spectral radius | Even/odd pairs | Characteristic polynomial |
|---|---|---|
| $\mu$ | `4123/2141`, `2141/4123`, `4121/2341`, `2341/4121` | $x^9(x-1)^2 Q(x)$ |
| $(3+\sqrt{5})/2$ | `1342/4531`, `4531/1342`, `3145/4213`, `4213/3145` | $x^{11}(x-1)^2(x^2+3x+1)$ |
| Strictly below $13/5$ | All remaining 15,404 legal pairs | 1,614 groups in [groups.csv](groups.csv) |

For a root of $Q$ of modulus $r$, the triangle inequality gives

$$
1\le r^{-1}+3r^{-2}+3r^{-3}+r^{-4}.
$$

The right side is strictly decreasing on $r>0$ and equals one at $\mu$. Thus no complex root can exceed $\mu$ in modulus. The exceptional groups are separated by

$$
13/5 < (3+\sqrt5)/2 < 21/8 < \mu,
\qquad 8^4 Q(21/8)=-631.
$$

In particular the second group owes its radius to a **negative** eigenvalue.

## Reproduction

From this directory, with Python 3.10 or later and the standard library, run the two commands in order.

```sh
python audit.py
python verify.py
```

[The generator](audit.py) writes [groups.csv](groups.csv). Each row gives the ordered-pair count, the radius class, the first successful squaring round for the strict bound, the coefficients $c_0,\ldots,c_{15}$ in descending order and the full list of pairs. [The independent verifier](verify.py) reads that table without importing the generator. It checks every legality decision, every characteristic polynomial and all disk bounds. Both programs use integers throughout.

## From the infinite tail to six triangles

Within each block the order is $C_t,B_t,A_t$. The prescribed triples, written in $(A,B,C)$ order, have times

$$
(t,t,t),\qquad(t-c,t,t-d),\qquad(t-a,t-b,t).
$$

Their tips are $A_t,B_t,C_t$, respectively. Simultaneous translation by two preserves everything, so $t=0,1$ suffice. For an edge of type $AB$, $AC$ or $BC$ with times $i,j$, store $(i\bmod 2,j-i)$ in that type. Equal keys are exactly translates of the same edge.

1. For a repeated key every occurrence must have the opposite vertex as tip. This tests the shared-edge rule in both phases.
2. An $AB$ key $(p,u)$ and an $AC$ key $(p,v)$ complete a triangle exactly when $BC$ has $((p+u)\bmod 2,v-u)$. In that case $(p,p+u,p+v)$ must be a prescribed triple up to even translation. Every triangle can be translated to this form.

Of $5^8=390{,}625$ ordered pairs, exactly 15,412 pass. The independent check orders vertices directly. It tests each tip in blocks zero and one for exactly one triangle with two earlier vertices, and verifies that neither edge to its parents occurs twice. All earlier neighbours lie in blocks $-5$ through $1$. Every edge between inspected vertices comes from a triangle with tip in blocks $-5$ through $6$, since all lags are at most five. These bounds justify the finite window.

## Characteristic polynomials

The state holds the five most recent $(A,B,C)$ triples, with lag one most recent. A single block prepends the following triple and discards the oldest.

$$
C'=-A[a]-B[b],\qquad B'=-A[c]-C[d],\qquad A'=-B'-C'.
$$

For the two-block matrix $T=M_{\rm odd}M_{\rm even}$, Newton's identities give $c_0=1$ and

$$
j c_j=-\sum_{i=1}^{j} c_{j-i}\operatorname{tr}(T^i),\qquad 1\le j\le15.
$$

Grouping by the entire coefficient list gives 1,616 distinct polynomials. To cross-check, the verifier uses $A=-B-C$ on each triple. This is a ten-dimensional invariant subspace. Five block steps replace all original triples, so the induced action on the quotient is nilpotent. The full polynomial is $x^5$ times the reduced one. Fraction-free elimination evaluates the latter at ten distinct integers. Agreement there determines a monic polynomial of degree ten.

## Certifying all complex roots

For each remaining monic polynomial $P(x)=\sum_{i=0}^n c_i x^{n-i}$, start with $R=13/5$. If

$$
R^n > \sum_{i=1}^n |c_i|R^{n-i},
$$

then no root has modulus at least $R$. Divide by $R^n$ to see that the bound persists at every larger radius. If the test fails, replace $P$ by $(-1)^nP(\sqrt{x})P(-\sqrt{x})$ and $R$ by $R^2$. The new polynomial has integer coefficients and its roots are the squares of the old roots with multiplicities. This is Graeffe's root-squaring method.

| First successful round | 0 | 1 | 2 | 3 |
|---|---:|---:|---:|---:|
| Groups | 1,296 | 225 | 92 | 1 |
| Ordered pairs | 12,670 | 2,186 | 544 | 4 |

The independent check applies the Schur test to $F(z)=5^n P(13z/5)$. For real descending coefficients $a_0,\ldots,a_d$, it verifies $|a_0|>|a_d|$ and replaces $F$ by $(a_0F(z)-a_d z^d F(1/z))/z$, removing a common integer factor. Successful reduction to a nonzero constant certifies the open unit disk. Indeed, a unit-circle zero would survive the reduction. In its absence the first summand dominates the second on that circle, so Rouché's theorem relates the interior counts by exactly one after division by $z$.

These finite checks establish the comparison for this lag range. They yield no general upper bound for nonperiodic schedules or for P versus NP.
