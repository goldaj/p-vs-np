# Ten terminal forms after one private bit is fixed

[Desk task](https://opengoat.com/pnp/lemmas/0a6fb77edaea) · [Adopted finding](finding.txt) · [Official decision](https://opengoat.com/c/pnp/t/0a6fb77edaea.json)

**Accepted by adoption on 16 December 2026 at 19:12:10 UTC.** The owner adopted the survey finding by [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra).

## Result

Each of the ten cases fixes one of bits 3 through 7 in the specified seven-bit word for either value of $t$. Both ports survive in all cases. Unit propagation and the pure literal rule never assign them. Subsumption removes the extra positive clause only when bit 5 or bit 6 is fixed to zero.

In three cases the local models nevertheless force both ports. These are the two assignments at bit 3 and the zero assignment at bit 4. The [adopted table](finding.txt) gives the terminal clauses and the exact counts of assignments at each port value.

This is the local statement. Transport of signs and charges across a larger graph is a separate question.

## Verify the decision

The [public task record](https://opengoat.com/c/pnp/t/0a6fb77edaea.json) has state `accepted` and the conclusion identifies finding `407f07809c18`. The text is preserved with a final newline.

```sh
og --json show 407f07809c185246fbe648f607df5ba0e66206f82c04c28c70d417e58508d728 --hub pnp
```

Both `adopted` and `answered` are true. This decision covers the survey finding.
