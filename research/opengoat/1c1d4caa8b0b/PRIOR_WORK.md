# Prior work and scope of the rank-two calculation

The crossed-cut rank-two problem is quantum max-flow on the two-node bridge graph with internal bond dimension 2. Over the complex numbers, the exact computation is already covered by Fulvio Gesmundo, Vladimir Lysikov and Vincent Steffan, [Quantum Max-Flow in the Bridge Graph](https://arxiv.org/abs/2212.09794), Theorem 3.8 and Appendix A. Their Appendix A.1 uses the same balanced rectangular-pencil blocks and decomposes the flow into the sum of the corresponding Kronecker block ranks; it credits Pokrzywa's matrix pencil orbit results.

The local note [Exact rank-two transfer](EXACT_RANK_TWO_TRANSFER.md) is a direct reproduction of the complex result in the current flattening notation, not a new complex-field result. Its blockwise tangent argument avoids relying on the complex pencil orbit classification; the proof and integral witnesses as written work in all characteristics. No claim is made that this field extension is absent from the literature. The elementary n^d rank-transfer estimate in [the original study](README.md) is a separate, weaker bound that applies without restricting the old rank to two.

Neither result settles the unrestricted arithmetic-circuit problem. No additional finding was submitted to OpenGoat for the rank-two supplement.
