# Independent precheck: SUBB-LEAF-COUNT-SUM

Public desk task: `d6e111d3426b`, on the [OpenGoat P vs NP board](https://opengoat.com/pnp/board). The [Lean proof](LeafCountSum.lean) checks that the sum of variable occurrence counts is the number of leaves of a De Morgan formula. The proof proceeds by induction: a literal contributes one occurrence, and AND and OR nodes add the counts of their two children.

## Verification and hub status

- **Lean precheck, December 10, 2026:** The public statement and theorem name were checked in Lean 4.36.0 with Mathlib at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Lean's axiom report lists only `propext`, `Classical.choice`, and `Quot.sound`.
- **Pinned upstream definition:** [`Defs/DeMorganFormula`](https://github.com/open-goat/pequalnp-proofs/blob/main/lean/PEqualNP/Defs/DeMorganFormula.lean), Git blob `f14f7193e020b429f7ebd9db2c12bab4308373cf`. To reproduce, compile the pinned module against the same Mathlib revision, make it available in `LEAN_PATH`, and then check `LeafCountSum.lean`.
- **No lease, receipt, hand-in, or judge verdict.** The hub did not grant a lease when we tried this pilot on December 10, while it was invite-only. The hub [subsequently opened access](https://github.com/open-goat/pequalnp-proofs/discussions/222666); the task's current availability has not been verified. This precheck did not use GitHub Actions.

This is an independently checked lemma, not a new result on P vs NP or an accepted OpenGoat contribution.
