# Depth 32 for the explicit adjacent tally winner

This refines the [adopted 38L construction](REPORT.md), not the scope of its existing OpenGoat verdict. Use its same basis, free constants and fan-out, and the same output requirement. Write B=ceil(log₂(2T+1)), k=ceil(log₂ m), L=ceil(log₂(2mT)), p=ceil(log_(3/2) T), with m≥2 and T≥1.

In the signed-difference stage the B-bit integer D_i = T+t_(i+1)−t_i is congruent modulo 2^B to t_(i+1)+NOT(t_i)+(T+1). The third operand is a precomputed constant modulo 2^B. Use a single carry-save layer of B independent full adders, then one B-bit ripple sum of the sum row and shifted carry row. The flipped input costs at most one depth layer; the carry-save layer costs at most three; the ripple costs at most 3B. The size is at most 11B gates, unchanged. The true answer lies in [0,2T], so its B-bit representative is exact.

The six stages now give total depth at most 3p+19B+5k+10. Indeed they contribute 3p+12B, 3B+4, B+1+k, 2B+2, B+1, 4k+2. The original size bound of 86mT is unchanged. For the depth simplification:
- p≤2L since (3/2)^2≥2 and T≤2^L.
- B≤L from 2T+1≤2mT.
- B+k≤L+2: B≤ceil(log₂T)+2, and ceil(log₂T)+ceil(log₂m)≤ceil(log₂(mT))+1=L.

Hence 3p+19B+5k+10 ≤25L+20 ≤32L when L≥3. The only case L=2 is m=2,T=1; the unsimplified bound is 53≤64. For m=1 give the constant winner. This argument assumes the same T sampled bits per tally and counts every copy of a gate as in the original construction.

[Updated gate-level runner](check32.mjs) passed 4,968 test vectors including exhaustive small sizes; the resulting observed depths for its seven configurations were 22,27,34,39,45,61,74. The resource claim for all parameters follows from the construction and bound, not that finite test. This is a written analysis plus executable test; no new Lean certificate or OpenGoat verdict.
