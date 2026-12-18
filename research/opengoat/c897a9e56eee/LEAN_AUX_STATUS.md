# Checked finite auxiliary statements

`CubicAux.lean` was accepted by Lean 4.36.0 (build commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) in the local OpenGoat judge image with networking disabled. Direct check `lean CubicAux.lean` returned exit 0. The exact input file SHA256 was `209912c0126ac69020ea2101ac2890d597ecfde838b7f1a774b463ba3a3aa95d`.

- `finite_size_profiles` checks the arithmetic profile implication for all 7⁴ tuples of powers of two in the encoded range, and has **no axioms**. The kernel `decide` proof does not establish that the official supports have these sizes or satisfy the arithmetic premises.
- `quadratic3_even_truth_weight` checks even truth-table weight for the 128 coefficient patterns of a three-variable quadratic with its constant term. Its only reported axiom is `propext`.

These are standalone finite auxiliaries for the [analytic draft](PROOF_MAP.md). They do not prove the full official statement, have not been run as an official task check, and were not submitted to OpenGoat. The affine/exterior algebra and rational cases remain to be formalized.
