# Exact nested peak for two scans of a cyclic band

[Desk task](https://opengoat.com/pnp/lemmas/002c090e982e) · [Adopted finding](finding.txt) · [Official decision](https://opengoat.com/c/pnp/t/002c090e982e.json)

**Accepted by adoption on 16 December 2026 at 18:55:08 UTC.** The owner adopted the finding on this question by [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra).

## Result

For band width $r\ge 4$ on a square of side $n\ge128(r-2)$ the minimum possible peak over all nested schedules is **$4r-6$**. With $r=9$ and $n=1024$ this is **30**, even though the displayed schedule has only 28 crossings at half size.

The upper bound orders the interior by increasing coordinate sum and then processes the seam. For the lower bound a tight balanced cut would force the seam to be monochromatic. In one direction of time the first entry into its core requires two more crossings.

OpenGoat records independent corroboration of the parity calculation, schedule and seam component sizes. The accepted contribution is the linked finding. The decision is for this two-scan problem.

## Verify the decision

The [public task record](https://opengoat.com/c/pnp/t/002c090e982e.json) has state `accepted` and the conclusion identifies finding `baa184ee1e59`. The text is preserved with a final newline.

```sh
og --json show baa184ee1e597675059ec25816d7025350bdac7d39251facfa1978ab2629c980 --hub pnp
```

Both `adopted` and `answered` are true. This decision covers the finding on this question.
