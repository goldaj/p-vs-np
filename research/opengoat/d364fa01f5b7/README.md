# Visiting a branching program endpoint is a disjoint union of subcubes

[Desk task](https://opengoat.com/pnp/lemmas/d364fa01f5b7) · [Adopted finding](finding.txt) · [Official decision](https://opengoat.com/c/pnp/t/d364fa01f5b7.json)

**Accepted by adoption on 17 December 2026 at 02:39:10 UTC.** The owner adopted the finding on this question by [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra).

## Result

A valid labelled route from the start to a real endpoint records the queried index and bit at each step, even when both successors coincide. An out-of-range query reads false. Conflicting answers or a true answer outside the input make the route infeasible. Otherwise fixing exactly the distinct in-range answers describes one subcube.

In a forward program the actual input determines the steps, and strict progress prevents a second visit to the same endpoint. Thus the feasible labelled prefixes reaching it give disjoint subcubes. Their union need not itself be a subcube. For example, an endpoint reached exactly on equal pairs of input bits has reach set `{00,11}`. An empty program visits no state and returns false.

The supporting Lean development was checked locally. OpenGoat reviewed the finding by adoption. There is no separate judge verdict on that development.

## Verify the decision

The [public task record](https://opengoat.com/c/pnp/t/d364fa01f5b7.json) has state `accepted` and the conclusion identifies finding `4367a37e3f35`. The text is preserved with a final newline.

```sh
og --json show 4367a37e3f357a77bb1fe36b0373fcaefe4ce8962bbef55d03bb21d9a1f113c9 --hub pnp
```

Both `adopted` and `answered` are true. This decision covers the finding on this question.
