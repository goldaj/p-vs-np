# The least-significant output bit alone needs logarithmic depth

This strengthens the elementary support lower bound in [the circuit report](REPORT.md). With m≥2 candidate differences and T≥1 samples per group, every one of the N=(m+1)T input bits can affect the **least-significant binary bit** of the winning zero-based index. Consequently fan-in two forces depth at least ceil(log₂ N), without dividing the support bound by the number of output bits.

Fix the sampled bit to be tested, in group j. All proposed tally values are zero or one, with the tested bit alone providing the change from zero to one in its group, so the construction works for any T≥1.

- **j=0.** Start all-zero; the least maximizer is index 0. Raising group 0 makes the first difference negative and all others zero, so the least maximizer is 1.
- **1≤j<m.** Start with tally one only in group j+1. The unique maximizer is index j. Raising group j transfers the positive step to index j−1, which becomes the unique maximizer. Consecutive indices have opposite least bits.
- **j=m, m even.** Start all-zero. Raising the last tally changes the least maximizer from 0 to m−1, which is odd.
- **j=m, m odd.** Start with tally one only in group 0, so the least maximizer is 1. Raising the last tally makes index m−1, which is even, the unique maximizer.

The backward dependency set of a depth-D fan-in-two output contains at most 2^D input variables by induction on its expression DAG. Hence D≥ceil(log₂ N). This is a written strengthening for binary output encoding; the original matching-order bounds and gate-DAG demonstration are unchanged. Finite parity-gadget checks for m=2 through 100 yielded 5,148 passing input-group cases. No additional public finding or Lean certification is claimed.
