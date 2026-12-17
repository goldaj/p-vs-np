# Sharper two-shape exponent by preserving both orientations

This is a transfer of an existing tensor theorem, not a new proof of that theorem or a second OpenGoat submission. The elementary [shape bound](REPORT.md) discards the smaller orientation group. One can retain both and apply the sharp crossing exponent to the restricted coefficient tensor. This gives a stronger bound in the regime of fixed word length k and alphabet size q growing.

Use the same central intervals I and J and the same two polynomial pieces, each of its own flattening rank at most s. Among the repeated-letter pairs (i,i+k), keep all pairs that cross both intervals; freeze both endpoints of every other pair to the same fixed letter. There are a pairs whose two cuts see the same orientation (endpoint signatures 00 and 11) and b with opposite orientation (01 and 10), where a+b >= 2 ceil(2k/3)-k. Index each of the four signature classes by its concatenated coordinate word. Each class remains on one side of each cut, so grouping only permutes indices in the two flattenings and preserves their ranks. The target becomes two crossing identity wires of dimensions q^a and q^b; it is not merely the larger single identity wire. Individual slice/fixing operations cannot raise either piece's original corresponding rank.

If a,b>0, apply [OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors*, Theorem 4.1 and Corollary 6.2](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf) (also [Peng, Corollary 2](https://hexagonmath.org/pdf/2611.01470v1) for the square crossing case). For t=a,u=b it gives the common-rank exponent sqrt(a^2+b^2) over every field on rectangular sizes d_X=2^(ma+o(m)), d_Y=2^(mb+o(m)). Setting m=floor((1−epsilon)log_2 q) makes both published wire dimensions fit inside the desired ones for large q, so restriction transfers the bound with (1−epsilon) in the exponent. Let epsilon tend to zero. This proves

    s >= q^(sqrt(a^2+b^2)−o(1))    for fixed a,b>0.

If a=0 or b=0, both cuts coincide up to transpose after restriction and 2s >= q^(a+b) by matrix rank. For fixed k only finitely many a,b are possible, so a uniform consequence as q grows is

    s >= q^((2 ceil(2k/3)−k)/sqrt(2)−o(1)).

One can round the exponent upward when the common pair count is odd by minimizing a^2+b^2 on integer splits, but a universal n^ceil(2k/3)/2 for arbitrary shape pairs is still not established. The exact sharp exponent pertains to the sliced two-wire tensor, not the original circuit. The elementary bound remains the explicit finite-parameter statement. A fixed alphabet can also be handled asymptotically by the finite-grid argument below. Nor does any bound apply to unrestricted multiplication-shape counts. No Lean certificate in this note.

## Uniform transfer for a fixed alphabet

Fix q≥2 and let k grow, allowing the interval pair and a,b to depend on k. For each fixed epsilon>0, if min(a,b)≤2epsilon*k then keep only the larger orientation group. Its rank bound gives log_q s≥max(a,b)−log_q 2 ≥sqrt(a²+b²)−2epsilon*k−log_q 2.

Otherwise round a/k and b/k downward to positive multiples t,u of epsilon with one full epsilon of slack in each (e.g. subtract one grid unit after flooring). Use m=floor(k log_2 q) in Theorem 4.1 and Corollary 6.2. The dimensions 2^(mt+o(m)) and 2^(mu+o(m)) fit inside q^a and q^b for large k. Monotonicity transfers the common-rank lower bound. For fixed epsilon there are finitely many possible grid pairs, so one threshold suffices for all choices of intervals. Their Euclidean norms differ from sqrt(a²+b²)/k by at most 2sqrt(2)epsilon. Letting epsilon decrease in the limiting lower bound yields

    log_q s >= (2 ceil(2k/3) − k)/sqrt(2) − o(k).

This still applies only to two fixed shapes per circuit. No unproved uniform bound on the error term of the tensor theorem is needed.

## What the interval geometry alone can force

Let M=2r−k. The common-pair method minimizes sqrt(a²+b²) when common crossings are as few and as evenly split as possible. These conditions can occur together: take I=[0,r), J=[floor(k/2),floor(k/2)+r). The two orientation classes then have sizes r−floor(k/2) and r+floor(k/2)−k. Their sum is M and their difference is at most one. This is sharp for the coarse choice of arbitrary central intervals, not a proof that a circuit can evade stronger arguments by varying its shapes or by exploiting the wires discarded in the projection.
