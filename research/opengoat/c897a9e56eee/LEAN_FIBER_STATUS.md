# Checked finite cubic fiber table

Lean 4.36.0 build 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9 accepted `CubicFiber.lean` locally in the network-disabled judge image, exit 0. Exact input SHA256 `c994d9bbfd68712ada737b4952d19827f68c06f1d17c335cf330b88adc8948d3`.

- `fiber_weight_table` checks all 128 three-bit cubic fibers (8 possible quadratic coefficient triples × 8 linear triples × two constants). The truth weight lies in 1,3,5,7 and is extreme 1 or 7 exactly for the linear tuple determined by the quadratic coefficients. Reported axiom: `propext`.
- `varying_fiber_lower_bound` checks the arithmetic 128 lower bound if at most half the 64 fibers are extreme and each other weighs at least three. `reduce_complement_limit` checks that the formula 64+6m when below 96 forces m≤5. Reported axioms for each: `propext`, `Quot.sound`.

These lemmas do not infer the maximum number of extreme fibers from the official affine assumptions, prove the six-variable degree bound, or formalize the remaining weighted affine cases. No official task check or submission was made.
