# One circle isolates the dominant pole for every lag from 5 onward

[OpenGoat survey a60ead220589](https://opengoat.com/pnp/lemmas/a60ead220589) · [Task record](https://opengoat.com/c/pnp/t/a60ead220589.json) · [Charged maximum](https://opengoat.com/pnp/lemmas/9a6c0d60ecec) · [Numerator question](https://opengoat.com/pnp/lemmas/ac314f6f9344)

**For every $L\ge5$, there is a unique zero $r$ inside $|z|\le3/4$.** It is simple, real, and lies between $3/5$ and $7/10$. For all initial labels of modulus at most one, the output of the stationary $(1,L,2,L)$ tail satisfies

$$
\left|r^k A_k-c\right|\le 108(14/15)^k \qquad(k\ge1).
$$

The coefficient $c$ depends on the history. The bound also covers cancellation of the pole. An application below gives the leading term of the charged maximum, including its dependence on the integer lag.

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). OpenGoat published [finding `e66c5e586642`](finding.txt) on 16 December 2026. The [official decision](https://opengoat.com/c/pnp/t/a60ead220589.json) records adoption of this finding on 16 December 2026 at 16:19:22 UTC. The decision covers the text of the finding. Supporting checks are provided separately below.

## 1. Reduce to the scalar output

Use the recurrence identified in [finding a6206dd3613c on the parent task](https://opengoat.com/c/pnp/t/9a6c0d60ecec.json). At positive times,

$$
B_k=-A_{k-2}-C_{k-L},\qquad C_k=-A_{k-1}-B_{k-L},\qquad A_k=-B_k-C_k.
$$

For $k>L$ the delayed pair sums to $-A_{k-L}$. For $1\le k\le L$ the pair comes from the arbitrary history at times $1-L,\ldots,0$. Multiplying by $z^k$ and summing gives

$$
\begin{aligned}
P_L(z)&=1-z-z^2+z^L,\\
N(z)&=A_0(z+z^2)+A_{-1}z+\sum_{j=1}^L(B_{j-L}+C_{j-L})z^j,\\
F(z)&=\sum_{k\ge1}A_k z^k=N(z)/P_L(z).
\end{aligned}
$$

The longer denominator in the numerator question equals $(1-z^L)P_L(z)$. Multiplying $N$ by the same factor gives that representation. To recover the series of $B,C$ from $F$, move the delayed terms to the left. The resulting two-by-two matrix has diagonal entries 1 and off-diagonal entries $z^L$. Its determinant $1-z^{2L}$ contributes no zero in the open unit disk.

## 2. A contour with explicit slack

On $|z|=R=3/4$, write $z=R e^{i\theta}$. Then

$$
|1-z-z^2|=R|1+z-1/z|\ge R(1+(R-1/R)\cos\theta)\ge R+R^2-1=5/16.
$$

For $L=5$, $R^5=243/1024$ leaves a gap of $77/1024$. For $L\ge6$ the gap increases. By [Rouché's theorem](https://dlmf.nist.gov/1.10.iv), $P_L$ and $1-z-z^2$ have the same number of zeros inside the circle, counted with multiplicity. The quadratic roots are $1/\varphi$ and $-\varphi$ for $\varphi=(1+\sqrt5)/2$. Exactly one is inside.

At $3/5$, $P_L$ is positive. At $7/10$ it is at most $P_5(7/10)=-2193/100000$. Hence the sole inner zero is real and simple, and every other zero has modulus strictly greater than $3/4$.

## 3. Residue and uniform error

Factor $P_L=(1-z)(1-\sum_{j=2}^{L-1}z^j)$. The weights $r^j$ with $2\le j<L$ sum to one. Consequently

$$
3/5<2(1-r)\le D=-rP_L'(r)=(1-r)\sum_{j=2}^{L-1}j r^j=r+2r^2-Lr^L<42/25.
$$

Set $c=N(r)/D$. The residue of $F$ at $r$ is $-rc$. For $|z|=s<1$ the triangle inequality gives $|N(z)|\le 2s+s^2+2s/(1-s)$. Taking $s=r$ gives $|c|<11$. The history $A_0=1$ with every other initial label zero gives $c>(3/5+9/25)/(42/25)=4/7$. A zero numerator at $r$ instead makes the singularity removable.

Apply the [residue theorem](https://dlmf.nist.gov/1.10.iv) to $F(z)z^{-k-1}$. The residues at zero and at $r$ are $A_k$ and $-cr^{-k}$. On the circle the numerator is at most $129/16$ in modulus. Therefore

$$
|A_k-cr^{-k}|
=\left|\frac{1}{2\pi i}\int_{|z|=R}\frac{F(z)}{z^{k+1}}\,dz\right|
\le \frac{129/16}{77/1024}R^{-k}=\frac{8256}{77}(4/3)^k.
$$

Multiplying by $r^k$ proves the stated error bound, since $r/R<14/15$.

## 4. Consequence for the charged maximum

Let $M_m$ be the maximum of $|A_{m-L}|$ over the unit box of histories and integers $5\le L<m$. Define

$$
q=\varphi^{-1},\qquad a=\frac1{q\sqrt5},\qquad
C=\frac{2q+q^2+2q/(1-q)}{q+2q^2}.
$$

Then, with $x_L=mq^L$,

$$
m q^m M_m=C\max_{5\le L<m}x_L e^{-a x_L}+o(1).
$$

To see this, write $r_L=r$. The history with all labels equal to one maximizes $|N(r_L)|$ by positivity. Write $c_L$ for its residue coefficient. The uniform error above bounds the change in the scaled maximum by $108m(4q/3)^m$, which tends to zero. It remains to maximize $c_L x_L(q/r_L)^{m-L}$.

Subtract the equations for $q$ and $r_L$ to get

$$
r_L-q=\frac{r_L^L}{1+r_L+q}.
$$

Since $r_L<7/10$, this gives $L(r_L-q)\to0$ and $(r_L/q)^L\to1$. Hence $\log(r_L/q)\sim a q^L$, and substitution into the numerator and derivative gives $c_L\to C$.

For $x_L$ in any fixed compact interval inside $(0,\infty)$, $L=\log_\varphi m+O(1)$. Thus $(m-L)\log(r_L/q)=a x_L+o(1)$ uniformly there. The small-$x_L$ tail costs at most $11x_L$. In the large-$x_L$ tail, $L\le m/2$ for all sufficiently large $m$ and

$$
\log(r_L/q)\ge(r_L-q)/r_L\ge q^L/2.
$$

The contribution is at most $11x_L e^{-x_L/4}$. Both tail bounds tend to zero as the compact interval expands. This proves the claimed formula for the discrete maximum.

In particular the leading factor depends periodically on $\log_\varphi m$ up to $o(1)$. Writing $t$ for its fractional part, the limiting profile is $C\max_{j\in\mathbb Z}\varphi^{t-j}\exp(-a\varphi^{t-j})$. The maximizing index is one of the two integers bracketing $t+\log_\varphi a$ because $x e^{-a x}$ increases up to $1/a$ and decreases thereafter. These indices give admissible lags for large $m$. The profile reaches $C/(ae)$ exactly when the grid contains $1/a$.

## Lean checks requested in the adoption note

[`LagBounds.lean`](LagBounds.lean) checks two supporting steps. It compiles without warnings in the pinned judge image. Reproduce the standalone check with `og lean LagBounds.lean --hub pnp --warnings`. These lemmas are supplementary work on this branch. The adoption above concerns the survey text.

1. For the two delay equations $B+z^L C=U$ and $C+z^L B=V$, the lemma `delay_elimination` clears each other term over a commutative ring without division. Both resulting equations have the factor $1-z^{2L}$. The lemma `delay_nonzero` rules out zeros for $L>0$ and multiplicative size strictly below one, including the complex modulus.
2. The lemma `grid_bounds` proves a rational bound uniform in **all** integer pairs $k,L\ge0$ under the root identity and the stated numerical bounds. Write $k=m-L$, $u=q/r_L$, $x=mq^L$, and $y=c x u^k$ for $0\le c\le11$. Then $y\le11x$ and $xy\le176$. For $x>0$ this gives $y\le\min(11x,176/x)$. It controls both tails of the discrete maximum without a split at $L=m/2$.

The proof bounds $Lq^L$ by $3$, obtains $q^L\le2(1-u)$ from the root equation, then proves $(4+kq^L)^2u^k\le16$ by induction. Since $x\le4+kq^L$, the last bound controls $x^2u^k$ directly. The root isolation, coefficient estimate and convergence on compact intervals remain analytic arguments in this note.

## Reproduction and scope

Run `python check_bounds.py` with Python 3 and assertions enabled. [The script](check_bounds.py) checks the rational constants and uses integer bisection and outward rounding at scale $2^{240}$. It bounds the normalized error for every unit-bounded history by summing the errors of the numerator monomials with multiplicity. It also compares a signed three-coordinate recurrence against the scalar generating function. The run covered lags 5 through 32 and 48, 64, 96, 128 at times 0 through 256, for 8,224 interval tests.

The complex-analysis argument supplies the proof for all lags and times. The finite checks serve as a reproducibility aid. The history in the parent optimization is freely specified. Realizability from charged graph seeds is a separate question.
