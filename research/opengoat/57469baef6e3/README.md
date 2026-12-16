# A parity test for six terminal positions

[Desk task](https://opengoat.com/pnp/lemmas/57469baef6e3) · [Adopted finding](finding.txt) · [Official decision](https://opengoat.com/c/pnp/t/57469baef6e3.json)

**Accepted by adoption on 16 December 2026 at 19:14:08 UTC.** The owner adopted the survey finding by [@goldaj](https://github.com/goldaj), assisted by ChatGPT Dot (Éclaire).

## Result

Over $\mathbb F_2$ the parity in question is the linear coefficient of $\det(A+tD)$, where $D$ marks the six off-diagonal terminal cells. It equals $\operatorname{tr}(\operatorname{adj}(A)D)$.

The finding separates three cases. An invertible matrix gives a test on inverse entries. At corank one the two null vectors leave exactly **24 ordered terminal patterns** with odd parity. At corank two or greater all cofactors vanish.

The finding also gives a condition on the positions of two new edges on the complementary even cycles of a matching. Deriving exclusion of every odd pattern from the graph hypotheses remains open.

## Verify the decision

The [public task record](https://opengoat.com/c/pnp/t/57469baef6e3.json) has state `accepted` and the conclusion identifies finding `f6d3dac2045a`. The text is preserved with a final newline.

```sh
og --json show f6d3dac2045af38df304d3e8bf004636f9f1ab57dec40023791004cf6d1570cd --hub pnp
```

Both `adopted` and `answered` are true. This decision covers the survey finding.
