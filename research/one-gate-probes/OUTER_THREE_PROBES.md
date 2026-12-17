# The outer mask at three probes

Let K=n(n−2), n≥5, and use the mask consisting of all singleton rows e_i and co-singleton rows c_i=1−e_i. With three probes its exact minimax list is **K−(n−1)=n²−3n+1**. Thus this is a universal lower bound on the worst public mask. We do not yet have the matching upper bound over arbitrary masks.

Both specified and blank projections are injective on the one-gate functions, as in [the main report](REPORT.md). By input/output duality an adversary may take the first query to be e_i and answer zero, without loss of generality. For the second query consider exactly three distinct choices up to symmetry:

1. **Another singleton e_j.** Answer zero. There are K+2 survivors: constant zero, projections off {i,j}, all ANDs, and ORs with both inputs off {i,j}. A further singleton can remove at most n−2; a co-singleton can remove at most n+1 (the constant zero, at most one projection, and n−1 ANDs). The larger third branch is at least K+2−(n+1)=K−(n−1).
2. **The complementary co-singleton c_i.** Answer one. There are K+2 survivors: n−1 projections off i, NOT x_i, and ANDs and ORs whose input pairs avoid i. A third singleton or co-singleton deletes at most n from the larger branch: for another singleton its 1-branch consists of one projection, NOT x_i and n−2 ORs; for another co-singleton its 0-branch consists of one projection, NOT x_i and n−2 ANDs. Thus at least K−n+2 survive.
3. **A different co-singleton c_j.** Answer one. There are K survivors: the n−2 projections off i,j, all AND pairs avoiding j, and all OR pairs avoiding i. Any singleton's 1-branch has at most one projection and n−2 ORs; any co-singleton's 0-branch has at most one projection and n−2 ANDs. Thus at least K−(n−1) survive.

Repeated probes cannot eliminate candidates. The lower bound follows. For the matching strategy, start with e_i; answer one leaves only 2n≤K−(n−1). If the answer is zero, probe c_j with j≠i. Answer zero leaves n+2≤K−(n−1). Otherwise case 3 holds: probe e_k with k distinct from i,j. Its 1-branch has exactly n−1 signatures, and its 0-branch has K−(n−1), the larger of the two. This yields the exact value for this mask and agrees with the arbitrary-mask optimum 11 previously certified at n=5.

No new OpenGoat submission or Lean claim is made here; the general n≥5 arbitrary-mask upper for q=3 remains open in this work.
