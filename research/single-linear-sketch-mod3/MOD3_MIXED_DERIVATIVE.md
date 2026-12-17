# MOD3: exact mixed derivative, and a sharp limit on what it proves

Read-only context: [OpenGoat coordinate-kernel question](https://opengoat.com/c/pnp/t/091a4e778cf6) already records a separate constructive positive answer; this note is not a contrary finding and was not submitted. In particular, a mixed derivative sums the whole binary subcube in GF(2); flipping all selected bits once is not a mixed derivative.

Write g(w) for the indicator of w divisible by three. Define D(0,w)=g(w) and D(t+1,w)=D(t,w) XOR D(t,w+1). The file `Mod3MixedDerivative.lean` proves for all k and w that D(k+1,w) is 1 exactly when `(w + 2*(k+1)) mod 3 != 0`. In a t-dimensional fiber this computes parity of the MOD3 truth values, with w the fixed Hamming weight off its free coordinates. Lean compiled the exact file inside the pinned, offline OpenGoat judge image (digest 908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb); the theorem reports `propext` and `Quot.sound`. This was a local Lean check, not an OpenGoat task receipt.

## Consequence (analytic, not formalized here)

Suppose S hits all ignored coordinate sets, with t=|S|≥1. Each XOR term has parity zero on each S-fiber: at least one free coordinate is ignored, so pair the assignments differing only on it. Therefore any such XOR makes at least one error for every fiber where MOD3 has odd parity. With uniform inputs this gives an error fraction at least

    2^(-t) Pr[ W+2t is nonzero modulo 3 ],  W ~ Bin(n-t, 1/2).

The scaling is about (2/3)2^(-t) as n-t grows; it does not give a dimension-independent bound when t grows. For the t distinct singleton ignored blocks that form S, the bound is exact: flip the single all-zero-free-coordinate input in each odd fiber. The repaired function has zero S-derivative, hence no monomial in its square-free GF(2) normal form contains S, and each remaining monomial can be assigned to a singleton it omits. A small JS test checked the parity identity and repair on 2,036 fibers, with 1,357 odd fibers, for 1 ≤ t ≤ n ≤ 10. The formal theorem is stronger than that finite identity test but does not formalize the error bound or solve the general MOD3 approximation question.
