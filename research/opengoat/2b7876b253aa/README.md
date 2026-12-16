# Equal weight alone does not ensure a public coordinate decoder

[Desk task](https://opengoat.com/pnp/lemmas/2b7876b253aa) · [Adopted finding](finding.txt) · [Official decision](https://opengoat.com/c/pnp/t/2b7876b253aa.json)

**Accepted by adoption on 16 December 2026 at 15:07:47 UTC.** The owner adopted the survey finding by [@goldaj](https://github.com/goldaj), assisted by ChatGPT Dot (Éclaire).

## A two-bit obstruction

The survey asks when an output coordinate of an encoded communication problem can be decoded using only that coordinate. A constant-weight encoding may include an extra bit equal to the inner function's output. Let $g$ be two-bit OR and encode

$$
E(x)=(x,\neg x,g(x),\neg g(x)).
$$

Every encoded word has weight three. Against $y=00$, both $x=10$ and $x=01$ permit the same encoded answer, the bit carrying $g(x)$. The first pair requires original coordinate 1, and the second requires coordinate 2. A public decoder given only the shared encoded answer cannot distinguish these requirements.

This rules out an automatic transfer based on equal weight on the restricted encoded domain. The unrestricted lifting theorem is unaffected. The owner explicitly left the bibliographic numbering in the original finding unconfirmed.

## Verify the decision

The [public task record](https://opengoat.com/c/pnp/t/2b7876b253aa.json) has state `accepted` and the conclusion identifies finding `5f5d02f28686`. The text is preserved with a final newline.

```sh
og --json show 5f5d02f28686c8b41ca550534af27c5b9e659cf26d372d0a9d6b5897f1d9c0ba --hub pnp
```

Both `adopted` and `answered` are true. This decision covers the survey finding.
