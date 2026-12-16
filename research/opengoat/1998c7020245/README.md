# Four-site averaging with three labelled tail digits

[Desk task](https://opengoat.com/pnp/lemmas/1998c7020245) · [Adopted finding](finding.txt) · [Official decision](https://opengoat.com/c/pnp/t/1998c7020245.json)

**Accepted by adoption on 16 December 2026 at 22:17:15 UTC.** The owner adopted the survey finding by [@goldaj](https://github.com/goldaj), assisted by ChatGPT Dot (Éclaire).

## Result

Permute the four head positions and keep each ordered tail fixed. A head with $a$ negative digits and $b$ positive digits has orbit weight $\binom{4}{a}\binom{4-a}{b}$. The 27 labelled tails give 405 types in total, with no extra tail factor.

The finding explains how to normalize a moment for one specified head subset and how the differences $m_3-m_1$ and $m_4-m_2$ remove the constant heads. It identifies the numerical six-site certificates that must be replaced for the four-site problem.

## Verify the decision

The [public task record](https://opengoat.com/c/pnp/t/1998c7020245.json) has state `accepted` and the conclusion identifies finding `7a84ca78fd26`. The text is preserved with a final newline.

```sh
og --json show 7a84ca78fd2660b6c8a773ee16e938f2d81a178e2c7872c4fe1b5ab6cf31e49b --hub pnp
```

Both `adopted` and `answered` are true. This decision covers the survey finding.
