# Ten independent history differences for a legal alternating tail

[Desk task](https://opengoat.com/pnp/lemmas/1fdaf2ddbda1) · [Adopted finding](finding.txt) · [Official decision](https://opengoat.com/c/pnp/t/1fdaf2ddbda1.json)

**Accepted by adoption on 16 December 2026 at 15:07:45 UTC.** The owner adopted the survey finding by [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra).

## Construction and scope

For a legal alternating tail with lags in $\{1,\ldots,5\}$, the finding constructs eleven balanced prefixes. Each has ten vertices per colour and 27 charged vertices. They all reach the even phase at block 10 with $A=-B-C$ in each exposed triple.

The reduced history consists of five $B$ and five $C$ entries. From the common prefix, change exactly one of these entries and the corresponding $A$ entry. In the reduced coordinates, **common prefix minus variant** gives the positive unit vector at that position. The adopted text uses the reverse subtraction and obtains its negative. Both conventions give a basis of differences.

The exposed vertices are independent, and their older parent sets are disjoint across colours. These facts prevent unintended triangles at the join. The argument assumes the continuing tail already obeys its own triangle rules. A nonzero left eigenvector therefore has nonzero pairing with at least one of the eleven histories, including in the case of tied dominant roots.

## Verify the decision

The [public task record](https://opengoat.com/c/pnp/t/1fdaf2ddbda1.json) has state `accepted` and the conclusion identifies finding `315b9b54565f`. The text is preserved with a final newline.

```sh
og --json show 315b9b54565f72ab6d79e32dcd9168c3b63e145b97c225a877e2212643c68118 --hub pnp
```

Both `adopted` and `answered` are true. This decision covers the survey finding.
