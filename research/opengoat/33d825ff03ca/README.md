# Packing a disconnected valid shore

[Desk task](https://opengoat.com/pnp/lemmas/33d825ff03ca) · [Adopted finding](finding.txt) · [Official decision](https://opengoat.com/c/pnp/t/33d825ff03ca.json)

**Accepted by adoption on 16 December 2026 at 23:17:05 UTC.** The owner adopted the survey finding by [@goldaj](https://github.com/goldaj), assisted by ChatGPT Dot (Éclaire).

## The correction

Count isolated vertices among the $t$ tree components. The union of the cyclic cores then has edge excess $t-1$. The argument uses the irregular Moore bound of Alon, Hoory and Linial to control $t$ through this excess.

For a shore of $n$ vertices and girth bound $g$, set $R=\lfloor(g-2)/2\rfloor$ and $b=1+\lfloor R/2\rfloor$. The construction uses at most $t+\lfloor(n-t)/b\rfloor$ centres. Each induced path survives deletion of crossing marks. The tree term remains necessary.

The [full argument and primary reference](https://github.com/goldaj/p-vs-np/blob/a569cfe0b3dabaf523ff507f826136301f5f1c6f/research/opengoat/33d825ff03ca/README.md) are preserved on the research branch.

## Verify the decision

The [public task record](https://opengoat.com/c/pnp/t/33d825ff03ca.json) has state `accepted` and the conclusion identifies finding `7814dfa15412`. The adopted text is preserved with a final newline.

```sh
og --json show 7814dfa154129cecfd9315a91b32735b3a1100142a811f0cc783c1e108a945f2 --hub pnp
```

Both `adopted` and `answered` are true. This decision covers the survey finding.
