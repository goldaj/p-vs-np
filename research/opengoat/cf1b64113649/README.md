# Removing redundant rectangle tests when row 18 is free

[Desk task](https://opengoat.com/pnp/lemmas/cf1b64113649) · [Adopted finding](finding.txt) · [Official decision](https://opengoat.com/c/pnp/t/cf1b64113649.json)

**Accepted by adoption on 17 December 2026 at 02:18:31 UTC.** The owner adopted the survey finding by [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra).

## Result

On the 25 by 30 affine nonincidence board, removing the free row from the price computation leaves **74,240 maximal middle tests**. Each of the 240 strict containments comes from a 6 by 9 closed box through row 18. Its five remaining rows gain a column, so the resulting 5 by 9 test is dominated by a 5 by 10 test. Keep the 760 larger tests separately.

For the full cap of 3,000, each of the **75,000** retained tests is necessary if the nonnegative cell prices can be chosen independently up to 68. To isolate one test with `k` cells, assign each of its cells `floor(3000/k) + 1` and every other cell zero. All other retained tests miss at least one of these cells. The necessity argument depends on the allowed prices and does not address additional support restrictions.

## Verify the decision

The [public task record](https://opengoat.com/c/pnp/t/cf1b64113649.json) has state `accepted` and the conclusion identifies finding `8ea89fe0a4b7`. The text is preserved with a final newline.

```sh
og --json show 8ea89fe0a4b7037b9c3f89f9ab39706ed8b43398456b0e1908adbdb1a49ff780 --hub pnp
```

Both `adopted` and `answered` are true. This decision covers the survey finding.
