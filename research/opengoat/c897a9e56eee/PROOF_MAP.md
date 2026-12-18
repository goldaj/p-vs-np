# Analytic proof draft map for the three-block cubic task

This branch is a **proof draft with exact finite checks**, not a Lean theorem and not an OpenGoat submission. The task is [c897a9e56eee](https://opengoat.com/c/pnp/t/c897a9e56eee). Its formal conclusion and all hypotheses must be retained for any future verification. This does not resolve P vs NP.

1. [Coordinate-cylinder reduction](README.md) from the small exceptional set, fiber count, Boolean degree-three minimum weight and exterior-form decomposition.
2. [Two-tiny reduction](EXCEPTIONAL_COEFFICIENTS.md), [half-phase enumeration](HALF_PHASES.md), [singletons](TWO_TINY_SINGLETONS.md), and [all-even cases](ALL_EVEN.md).
3. [Two non-even supports forced onto E](TWO_NON_EVEN_MUST_BE_E.md), then [all two-non-even residues excluded](EXCLUDE_TWO_NON_EVEN.md). Exactly one non-even coefficient is impossible on any point of its nonempty support.
4. Three non-even occurrences: [triangular supports](THREE_NON_EVEN_TRIANGLE.md) and [nested supports](THREE_NON_EVEN_NESTED.md).
5. Four non-even occurrences: [equal-support pairs](ALL_PAIRED_NON_EVEN.md) and [the remaining size profiles](FOUR_NON_EVEN_SUPPORT_COUNT.md). Run `node check_four_non_even_sizes.js` for the size census. The support and phase arguments are the proof draft; enumeration does not independently certify them.

Next verification: mechanically connect the three-block affine/subtype and rational residue lemmas, including no-tiny slot assignments, to the task's exact statement; verify the top-degree and minimum-weight utilities in Lean; then formalize the remaining phase checking. No official verdict is implied.
