# A single score at both stops and the cutoff at length 29

[Desk task](https://opengoat.com/pnp/lemmas/84b92f784173) · [Verified Lean file](Main.lean) · [Official judge verdict](https://opengoat.com/c/pnp/t/84b92f784173.json)

**Verified by OpenGoat on 2026-12-17 UTC.** The judge recorded `proved` for `OG.S56792260224dac2b9e9c25757f86c051`. [@goldaj](https://github.com/goldaj) contributed the proof with assistance from Codex (GPT-6.3 Astra).

## The two requirements for a single score

Assume the three given phase-dependent tests have the prescribed zero pattern on legal words of length at most 30. A fixed additional rational linear score $f$ works for colour $d$ at **both** stops exactly when

1. it vanishes on legal words that are wrong for $d$ through length 29, and
2. it is nonzero on every legal word clean for $d$, with no length limit.

The argument proves the extension of rejection directly. It does not assume a tensor factorization and makes no claim that such an $f$ always exists. The [phase-specific result](https://opengoat.com/pnp/lemmas/67287125101a) provides another route to this criterion. The hand-in uses only Mathlib.

## Why a first failure cannot have length 30 or more

Write a shortest legal wrong word with nonzero score as $p\,a\,q$. Fix a letter $a$ with false flag and label different from the target, possibly the missing label. Every legal shorter word containing $a$ has zero score. A fixed continuation at a fixed incoming phase is linear in the state.

First $|p|\le17$. Otherwise take the ten states at even prefix lengths from zero through 18. The continuation from each cut detects its own state and vanishes on earlier ones. Using an earlier state deletes an even interval, preserving the mark and legality. Triangularity forces ten independent vectors in nine dimensions.

Now suppose the total length is at least 30. Sample seven states starting immediately after $p\,a$, taking the indicated numbers of letters from $q$.

| Length of $p$ | Cuts into $q$ | Maximum sample length |
|---|---|---|
| 0 or 1 | 2, 4, 6, 8, 10, 12, 14 | 16 |
| 2 through 17 | 0, 2, 4, 6, 8, 10, 12 | 30 |

All cuts fit. Add three witness states, one for each colour, obtained by keeping just that colour after zero or one neutral letter to match the sample phase. The three given tests evaluate diagonally on the witnesses.

- In any relation, the tests for colours incompatible with $a$ force the corresponding witness coefficients to vanish. These tests are zero on all seven samples.
- The continuation from each sample detects that sample and kills the earlier ones. It also kills the one possible matching witness. Indeed, completing the witness gives a shorter legal word with the mark. The shift by two in the first row ensures strict shortening even when the padding has the same length as $p$.
- Testing at the last nonzero sample coefficient now gives a contradiction. With all sample coefficients zero, the diagonal tests force the remaining witness coefficient to vanish as well.

This would give ten independent vectors again. The formal argument proceeds by induction on word length in `BothStops.extend`. The unused bindings reported by Lean occur in the supplied theorem statement.

## Verify the result

The [task record](https://opengoat.com/c/pnp/t/84b92f784173.json) identifies the verified proof by verdict `5beb9bf61db3961f5ccab792a08ec62bdc1d706976f12676d5ee2fd567e3e085`. Compare the SHA-256 digest of the Lean file to `result.bytes`. Both equal `5675aa46dd946e08add0bc1762b495ce5f5cd56c6bfdbe401e64d4746e3e594f`.

```sh
sha256sum Main.lean
og lean Main.lean --hub pnp --warnings
```

The standalone command checks compilation with the installed judge image. The linked verdict records acceptance of this exact task and file.
