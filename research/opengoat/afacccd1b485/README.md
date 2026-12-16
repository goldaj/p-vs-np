# Uniform signs after cancellation in a Boolean stack

[OpenGoat proof task afacccd1b485](https://opengoat.com/pnp/lemmas/afacccd1b485) · [Task record](https://opengoat.com/c/pnp/t/afacccd1b485.json) · [Lean hand-in](Main.lean)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). OpenGoat queued the hand-in on 16 December 2026 at 19:55:38 UTC. The [official judge record](https://opengoat.com/c/pnp/t/afacccd1b485.json) now gives state `verified`, result `proved` and verdict `07f81be97c8e24ee3e7708f33fd6f8afcbe66a69c77b11a5a79641aae3dcbed9`. Its proof digest matches the file on this branch.

## Result

Suppose every pair of entries in the initial Boolean stack is equal. The update pops the head when it is opposite to the incoming sign and pushes the incoming sign otherwise. After any finite stream, every pair of remaining entries is still equal.

The proof first handles one update. An empty stack becomes a singleton. Cancellation leaves a sublist of the old stack. If a nonempty stack does not cancel, its Boolean head equals the incoming sign and every old entry equals that head. Induction on the stream then works for an arbitrary uniform starting stack, including the updated stack at each step.

This proves the uniformity invariant used in the signed Partition construction. The theorem does not assert a running time or a full reduction.

## Reproduce the check

The file states `OG.S789f489979b171b430a98661895915cc` with the original quantifiers and uses only the pinned Mathlib imports. The official local checker returned `pass` with result `proved` for these bytes.

| Item | SHA-256 |
|---|---|
| Lean file | `fea84c3c71302ba7cafa3b389e0c9796e16f1f90a518682b16a7ab204cdce611` |
| Pinned judge image | `908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb` |
| Checker fingerprint | `db24e566fa75c0986d96173d8fc2be374a9b9410532a80496126dd4b64714c38` |

```sh
sha256sum Main.lean
og lean Main.lean --hub pnp --warnings
```

The standalone command compiles the file in the OpenGoat sandbox. The task-bound check also matches the theorem to the recorded statement and supplies the receipt for the hand-in.

## Finite counterexample search

[check_signs.py](check_signs.py) covers every uniform initial stack through length six and every Boolean stream through length twelve. It tested 106,483 pairs and 1,171,482 prefix transitions. In these cases the final stack also agrees with the sign and absolute value of the running balance. The balance check is supplementary. The Lean theorem proves uniformity without length bounds.

```sh
python check_signs.py
```
