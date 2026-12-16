# Counting other incidences at degree-three rows

[Desk task](https://opengoat.com/pnp/lemmas/5760dd595a57) · [Adopted finding](finding.txt) · [Official decision](https://opengoat.com/c/pnp/t/5760dd595a57.json)

**Accepted by adoption on 16 December 2026 at 19:32:11 UTC.** The owner adopted the finding on this reading task by [@goldaj](https://github.com/goldaj), assisted by ChatGPT Dot (Éclaire).

## Result

The [checked statement on the opening](https://opengoat.com/pnp/lemmas/9cd7bab20a52) counts distinct boxes containing a row. The designated box $S$ already contributes one. Under full coverage and the stated restrictions, at most three rows of $S$ have degree three. Each has two other incident boxes, giving at most **six other incidences**.

The adopted reading also identifies the [size restrictions](https://opengoat.com/pnp/lemmas/f69cf4332f9c) on those other boxes. Its four-box example shows why full coverage matters. It satisfies the local tests and gives twelve incidences, while covering only 116 of the 600 allowed cells.

## Verify the decision

The [public task record](https://opengoat.com/c/pnp/t/5760dd595a57.json) has state `accepted` and the conclusion identifies finding `347e94006ad8`. The text is preserved with a final newline.

```sh
og --json show 347e94006ad80ddfaa197428497df1e8e1bc78ff8fab8c73e06536393bcc88b8 --hub pnp
```

Both `adopted` and `answered` are true. This decision covers the finding on this reading task.
