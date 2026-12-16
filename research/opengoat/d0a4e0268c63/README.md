# Quadratic evaluation rank on a Boolean fibre

[Desk task](https://opengoat.com/pnp/lemmas/d0a4e0268c63) · [Adopted finding](finding.txt) · [Official decision](https://opengoat.com/c/pnp/t/d0a4e0268c63.json)

**Accepted by adoption on 16 December 2026 at 14:31:48 UTC.** The owner adopted the survey finding by [@goldaj](https://github.com/goldaj), assisted by ChatGPT Dot (Éclaire).

## Result

Let $A\subseteq\{0,1\}^k$ and work over any field. For a degree-compatible monomial order, the standard monomials of the vanishing ideal of $A$ are squarefree. Their supports form a downset $D$ of size $|A|$. The rank of evaluation through degree $d$ equals the number of members of $D$ of size at most $d$.

For an integer $r\ge1$ with $2r\le k$ and **strict** density condition $4^r|A|>3^r 2^k$, the [missing-pair matching argument](https://opengoat.com/pnp/lemmas/357f60b25c33) leaves at least $s=k-2r+2$ coordinates. Every singleton and pair on them belongs to $D$, as does the empty set. In the space of squarefree polynomials of degree at most two, this gives

$$
\dim\ker(\operatorname{ev}_{A,\le2})
\le \left(1+k+\binom{k}{2}\right)-\left(1+s+\binom{s}{2}\right).
$$

## Verify the decision

The [public task record](https://opengoat.com/c/pnp/t/d0a4e0268c63.json) has state `accepted` and the conclusion identifies finding `66f2bcb3735b`. Its text is preserved with a final newline.

```sh
og --json show 66f2bcb3735b8c5d63d1fd6a740515cc599d4d18d6742ff8385023e6fe76ef56 --hub pnp
```

Both `adopted` and `answered` are true. This is a survey decision. The finite audit described in the finding is additional evidence, with the supporting script kept on the contributor's research branch.
