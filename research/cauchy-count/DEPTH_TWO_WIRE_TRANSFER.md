# A one-scale wire bound from the improved edit count

**Status:** written consequence, not Lean-checked and not separately submitted. This applies to depth-two linear factorizations with wire cost equal to the sum of input- and output-side support sizes of middle nodes (or any cost at least that large).

Write the target matrix as a sum of rank-one terms u_i v_i^T, and set w_i=|supp u_i|+|supp v_i|. Let W be the total number of wires. For any positive integer r below the matrix rank, choose the r terms with largest w_i to obtain a rank-at-most-r approximation. Put t=max w_i over the remaining terms, which is positive. Each remaining rectangle has size at most w_i²/4≤t w_i/4, using the arithmetic-geometric mean inequality. The selected r terms use at least rt wires, so the approximation changes at most

    (t/4) * sum_remaining w_i <= t(W-rt)/4 <= W²/(16r).

The last inequality follows by completing the square and permits any tie ordering. Cancellations in the residual only decrease the number of differing entries, so if the rank-r edit rigidity is R(r), then

    W >= 4 sqrt(r R(r)).

The same wire budget must fund both the r large terms and the omitted supports: dropping the rt term weakens the resulting constant. This specific inequality alone gives the maximum over its one-scale bounds, not a direct sum of nested selections. The separate [dyadic tail argument](DYADIC_WIRE_TRANSFER.md) gives a legitimate summation by changing the charges.

For Cauchy and any admissible positive r with n≥2 and r²≤n≤2^r, combine with the [written 1/4 edit constant](PRODUCT_RATIO_BOUND.md) to obtain

    W >= 2 n sqrt(log2(n/r)) >= sqrt(2) n sqrt(log2 n).

The unrounded finite edit bound in that note can be substituted directly in 4 sqrt(r R(r)). Using only the previously machine-checked 1/24 edit theorem in this written transfer gives W≥(4/sqrt(24)) n sqrt(log2(n/r)), not the strengthened constant. This is not a multifrequency counting argument, not a wire lower bound on arbitrary circuits of larger depth, and not a result resolving P vs NP.
