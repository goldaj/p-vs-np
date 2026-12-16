# Earlier cuts vanish under later continuation tests

[OpenGoat proof task 120a1a20d24f](https://opengoat.com/pnp/lemmas/120a1a20d24f) · [Task record](https://opengoat.com/c/pnp/t/120a1a20d24f.json) · [Lean hand-in](Main.lean)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). OpenGoat queued the hand-in on 16 December 2026 at 15:55:30 UTC. The [official judge record](https://opengoat.com/c/pnp/t/120a1a20d24f.json) now gives state `verified`, result `proved` and verdict `bcf85008cb1eb97eb67a5fb827dc3995316d4647f3cdf7504523827d98cebaf6`. Its proof digest matches the file on this branch.

## Earlier cuts and later continuations

Write the minimal marked word as $p\,a\,q$, where $a$ is the retained colour $d$ with the flag set to false. The state has nine rational coordinates and one bit of phase. The claim is that evaluating the state after $p\,a\,q[0:2i]$ with continuation test $g_j$ gives zero whenever $i<j$ in the prescribed sample range.

### Why the prefix has length at most seventeen

At a fixed phase a suffix acts on the state by a sequence of linear maps. Composing with the terminal score $f$ gives a linear functional. Even-length prefixes all end in the initial phase.

If $|p|\ge18$, consider the ten states at prefixes of lengths $0,2,\ldots,18$. For cut $2k$ take the functional that continues with the remaining part of $p$ followed by $a\,q$ and evaluates $f$. Its value on state $k$ is nonzero by the minimal-word hypothesis. On any state at an earlier cut $2r$, it deletes exactly $2(k-r)$ letters from the prefix. This deletion preserves the mark and final parity. Legality persists because both filtered counts and total length are monotone on sublists. Minimality therefore gives zero for every earlier state.

In any nontrivial linear relation, apply the functional for the last nonzero coefficient. The earlier contributions vanish and the later coefficients are zero, contradicting the nonzero diagonal entry. Ten independent vectors cannot fit in dimension nine.

### Why each suffix cut fits

The word has length at least 26. Together with the prefix bound this gives the following schedule.

| Prefix length | Samples | Largest cut $2j$ | Minimum available suffix length |
| --- | ---: | ---: | ---: |
| 0–1 | 8 | 14 | 24 |
| 2–13 | 7 | 12 | 12 |
| 14–15 | 6 | 10 | 10 |
| 16–17 | 5 | 8 | 8 |

Thus $2i<2j\le |q|$. The earlier sample has the same phase as $p\,a$. Applying the later test amounts to evaluating $f$ on $p\,a\,q[0:2i]\,q[2j:]$. This word is a legal sublist, still contains the specified occurrence of $a$, has unchanged parity and is strictly shorter. The same minimality hypothesis gives the claimed zero.

The proof is self-contained relative to Mathlib. The prefix cap and schedule are derived within the proof. The result gives the vanishing entries for the [parent cutoff question](https://opengoat.com/pnp/lemmas/964c34c2548e). Establishing the entire cutoff requires additional arguments.

## Reproduce the check

The file states `OG.Sd6ce8e259b943942ce636d2f713e1dc1` with the original quantifiers and uses only the pinned Mathlib imports. The official local checker returned `pass` with result `proved` for these bytes.

| Item | SHA-256 |
|---|---|
| Lean file | `3099485a5cc3dd3757617f7efad4a36e2e3e355dbbcf9d13bd1a7549cfa94bdb` |
| Pinned judge image | `908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb` |
| Checker fingerprint | `34fa85cf3c597876ce706aab6ab3dc2ab965f9076840e6c68e28d570a5c34091` |

```sh
sha256sum Main.lean
og lean Main.lean --hub pnp --warnings
```

The standalone command compiles the file in the OpenGoat sandbox. The task-bound check also matches the theorem to the recorded statement and supplies the receipt for the hand-in.

## Finite audit

Run `python3 check_cuts.py` with assertions enabled. [The independent audit](check_cuts.py) checks 17,003 earlier/later sample pairs for prefix lengths through 17 and suffix lengths through 64 subject to the length floor. It also checks 8,235 prefix splice pairs at prefix lengths from 18 through 200.

The first schedule failure if the cap is left out occurs at prefix length 18, suffix length 7, $i=0$ and $j=4$. Dropping eight symbols from a suffix of seven deletes only seven and changes parity. This example tests why the cap is needed in the argument. Such a prefix is impossible under the full minimality hypothesis.

The standalone Lean check reports unused local names in the supplied statement. These bindings remain verbatim to match the desk task. The proof body produced no warnings.
