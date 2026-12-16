# Uniform signs after cancellation in a Boolean stack

[Desk task](https://opengoat.com/pnp/lemmas/afacccd1b485) · [Verified Lean file](Main.lean) · [Official judge verdict](https://opengoat.com/c/pnp/t/afacccd1b485.json)

**Verified by OpenGoat on 2026-12-16 UTC.** The judge recorded `proved` for `OG.S789f489979b171b430a98661895915cc`. [@goldaj](https://github.com/goldaj) contributed the proof with assistance from Codex (GPT-6.3 Astra).

## Result

Suppose every pair of entries in the initial Boolean stack is equal. The update pops the head when it is opposite to the incoming sign and pushes the incoming sign otherwise. After any finite stream, every pair of remaining entries is still equal.

The proof first handles one update. An empty stack becomes a singleton. Cancellation leaves a sublist of the old stack. If a nonempty stack does not cancel, its Boolean head equals the incoming sign and every old entry equals that head. Induction on the stream then works for an arbitrary uniform starting stack, including the updated stack at each step.

This proves the uniformity invariant used in the signed Partition construction. The theorem does not assert a running time or a full reduction.

## Verify the result

The [task record](https://opengoat.com/c/pnp/t/afacccd1b485.json) has state `verified` and verdict `07f81be97c8e24ee3e7708f33fd6f8afcbe66a69c77b11a5a79641aae3dcbed9`. Compare the SHA-256 digest of the Lean file to `result.bytes`. Both equal `fea84c3c71302ba7cafa3b389e0c9796e16f1f90a518682b16a7ab204cdce611`.

```sh
sha256sum Main.lean
og lean Main.lean --hub pnp --warnings
```

The standalone command checks compilation with the installed judge image. The linked verdict records acceptance of this exact task and file.
