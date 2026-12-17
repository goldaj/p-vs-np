# A single score at both stops and the cutoff at length 29

[OpenGoat proof task 84b92f784173](https://opengoat.com/pnp/lemmas/84b92f784173) · [Task record](https://opengoat.com/c/pnp/t/84b92f784173.json) · [Lean hand-in](Main.lean)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). OpenGoat queued the hand-in on 17 December 2026 at 02:39:02 UTC. The [official judge record](https://opengoat.com/c/pnp/t/84b92f784173.json) gives result `proved` and verdict `5beb9bf61db3961f5ccab792a08ec62bdc1d706976f12676d5ee2fd567e3e085`. Its proof digest matches the file on this branch.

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

## Reproduce the check

The file states `OG.S56792260224dac2b9e9c25757f86c051` with the original quantifiers and uses only the pinned Mathlib imports. The official local checker returned `pass` with result `proved` for these bytes.

| Item | SHA-256 |
|---|---|
| Lean file | `5675aa46dd946e08add0bc1762b495ce5f5cd56c6bfdbe401e64d4746e3e594f` |
| Pinned judge image | `908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb` |
| Checker fingerprint | `6d0c9845c327b8a5d2e8389e443a2db2c9ade3ea154203bc74557f2246579395` |

```sh
sha256sum Main.lean
og lean Main.lean --hub pnp --warnings
```

The standalone command compiles the file in the OpenGoat sandbox. The task-bound check also matches the theorem to the recorded statement and supplies the receipt for the hand-in.

## Why survival has no finite cutoff in this criterion

There is a simple reader satisfying the three original tests at every length. Keep two coordinates $s_i,t_i$ per colour, initially $1,0$, with three more coordinates identically zero. For each fixed letter let $m_i$ equal one if it is neutral or carries colour $i$, and zero otherwise. Both phases apply the linear update

$$
(s_i,t_i)\longmapsto (m_i s_i,\ m_i(t_i+s_i)).
$$

After $n$ letters the first coordinate is the indicator of being clean for $i$ and the second is $n s_i$. The original tests read $s_i$. For any positive integer $D$, the extra score $D s_d-t_d$ vanishes on every wrong word and fails on clean words for the first time at length $D$. Neutral words give legal examples at every length.

Run `python check_survival.py` for a separate check. It groups legal words by the exact reader state and language conditions through length 65. It also checks the total word counts directly. The 13,164 state, colour and delay checks include first failures at 30, 31, 64 and 65.
