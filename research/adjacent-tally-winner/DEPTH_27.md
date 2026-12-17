# Depth 27 with the same gate bound

This is a sharper analysis of the [carry-save construction](DEPTH_32.md), with no changes to its gate network. Use a=ceil(log₂T), p=ceil(log_(3/2) T), B=ceil(log₂(2T+1)), k=ceil(log₂m), L=ceil(log₂(2mT)), with m≥2 and T≥1. The depth expression to bound is 3p+19B+5k+10.

- Always p≤2a because (3/2)^(2a)≥2^a≥T and 2a is an integer.
- If T is not a power of two, T≤2^a−1, hence B≤a+1. Also k+a≤L. In this case depth≤25a+5k+29≤25L+9, which is at most 27L when L≥5. When L<5 the only possible non-power T is 3 with m=2; p=3, B=3, k=1, L=4 and the bound is 81≤108.
- If T is a power of two (including 1), then B=a+2 and L=a+k+1. Thus depth≤25a+5k+48≤25L+3≤27L. The m=1 constant case remains trivial.

Consequently this construction uses at most **86mT gates and 27L depth**. The official verdict on the earlier OpenGoat study accepted depth 38L; it did not judge this refinement.

[CarrySave.lean](CarrySave.lean) compiles with the pinned OpenGoat image's Lean 4.36 in a network-disabled local container. It checks the three-input column identity, its induction for arbitrarily many columns, the signed modular representative, and the two linear resource inequalities assuming their stated parameters. The logarithm estimates and the rest of the circuit construction are written arguments, not a fully formalized circuit theorem or a new hand-in.
