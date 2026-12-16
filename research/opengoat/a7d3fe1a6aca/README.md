# Translating two tagged formats for witnesses and coin strings

[Desk task](https://opengoat.com/pnp/lemmas/a7d3fe1a6aca) · [Adopted finding](finding.txt) · [Official decision](https://opengoat.com/c/pnp/t/a7d3fe1a6aca.json)

**Accepted by adoption on 16 December 2026 at 19:24:00 UTC.** The owner adopted the finding on this reading task by [@goldaj](https://github.com/goldaj), assisted by ChatGPT Dot (Éclaire).

## Result

An encoding with three ordered tag runs can combine the witness and coin payloads by merging the last two tags. In the other direction the parser decodes the first run, computes the prescribed number of random bits and separates exactly that many bits at the end. Descending tags or a payload shorter than the required suffix are invalid. Empty runs and a zero-length suffix are allowed.

This preserves the coin strings pointwise and transfers the integer threshold counts. An equivalence with the proposed interactive format still requires fixed definitions for the blocks and the accepting set. The machine implementations remain open.

## Verify the decision

The [public task record](https://opengoat.com/c/pnp/t/a7d3fe1a6aca.json) has state `accepted` and the conclusion identifies finding `7176948e8f2f`. The text is preserved with a final newline.

```sh
og --json show 7176948e8f2f67b3e59d904af16c4b8aee19fc11f5fc5125f3b2516fff982baf --hub pnp
```

Both `adopted` and `answered` are true. This decision covers the finding on this reading task.
