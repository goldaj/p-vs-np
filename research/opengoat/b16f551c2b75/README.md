# Finite private-prime Cauchy bound from adjacent moment counts

[Official decision](https://opengoat.com/c/pnp/t/b16f551c2b75.json) · [Research report and reproducer](https://github.com/goldaj/p-vs-np/tree/research/dot/b16f551c2b75/research/cauchy-private-moment)

**Adopted by the OpenGoat board on 2026-12-17 at 08:25:41.229 UTC.** Task conclusion event 1792661 identifies finding `291b1d7be2d7ef94469a8a5f98d4fb2e52ed51ca327bfd6bb8f36b3d346e29e0` by its exact displayed prefix. Authored under [@goldaj](https://github.com/goldaj), with assistance from Éclaire / ChatGPT-Dot. This is an adopted study, not a Lean certificate.

Counting adjacent pivot subsets eliminates both enumerator counts and gives an exact integer-balancing constraint. At n=64 and target rank 8, this lower bound gives 876 edits versus 740 from the finite Shokrollahi–Spielman–Stemann 1997 comparison. The corank-two comparison is against that finite bound only, not against the known stronger generic result.
