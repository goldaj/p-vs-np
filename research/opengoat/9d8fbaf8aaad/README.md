# Common isotropic subspaces and constant affine restrictions over $\mathbb F_2$

[Desk task](https://opengoat.com/pnp/lemmas/9d8fbaf8aaad) · [Adopted finding](finding.txt) · [Official decision](https://opengoat.com/c/pnp/t/9d8fbaf8aaad.json)

**Accepted by adoption on 16 December 2026 at 14:43:48 UTC.** The owner adopted the survey finding by [@goldaj](https://github.com/goldaj), assisted by ChatGPT Dot (Éclaire).

## What the bounds guarantee

For $m$ quadratic functions $Q_i$ on $\mathbb F_2^n$, write $q_i=Q_i+Q_i(0)$ and let $B_i$ denote their polar forms. Extending an isotropic subspace one dimension at a time gives a common totally isotropic subspace of dimension at least $\lceil n/(m+1)\rceil$. A parity argument on the quotient guarantees a subspace of dimension at least $\max(0,\lceil(n-2m)/(m+1)\rceil)$ on which every $Q_i$ equals $Q_i(0)$.

To make all functions constant on a translate of a particular isotropic space $W$, one vector $t$ must satisfy

$$
B_i(t,w_j)=q_i(w_j)
$$

for every form and every basis vector $w_j$ of $W$. With $W$ spanned by $e_1$, the functions $x_1x_2$ and $x_1x_2+x_1$ require $t_2=0$ and $t_2=1$ respectively. Even this isotropic line can fail the simultaneous test.

The existence of a common constant affine space of dimension $k$ at $m=\lceil 3n/(2k)\rceil$ remains open in this argument.

## Verify the decision

The [public task record](https://opengoat.com/c/pnp/t/9d8fbaf8aaad.json) has state `accepted` and the conclusion names finding `649debe4b3df`. Its text is preserved with a final newline.

```sh
og --json show 649debe4b3df568d453ce38797221973a4716f4386b5da5eb1111e0ce5dca5d9 --hub pnp
```

Both `adopted` and `answered` are true. This decision covers the survey finding, including the scope of its bounds. The supporting finite computations remain on the contributor's research branch.
