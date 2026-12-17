# Two consequences of the single-sketch phase bound

## Exact maximizers and other phase frequencies

For the negative-weight phase sum, write q=-a with 0<a<1. The proof in
[REPORT.md](REPORT.md) applies termwise with a in place of 1/2, giving
the exact upper `((1+a)/2)^(d+1) + ((1-a)/2)^(d+1)` when n>d.
Equality for each unit information vector requires exactly one
nonpivot 1, and equality for the sum of any two such vectors requires
their nonpivot bits to cancel. Therefore every unit uses the same
nonpivot coordinate. Up to coordinate permutation, the only maximizing
kernel is the even-weight subspace on d+1 positions with all remaining
coordinates zero (d≥1). For a nonnegative q∈[0,1], just drop the
nonpivot weights from each q^|v|; coordinate kernels attain
`((1+q)/2)^d`. These statements are for phase second moments, not
optimal classification performance in each coset.

For fixed odd modulus m, a nonzero frequency j has autocorrelation
q^|v| where q=cos(2πj/m) lies strictly between −1 and 1. Both estimates
therefore decay exponentially with d. By the finite roots-of-unity
filter and Cauchy–Schwarz, every residue's conditional probability
approaches 1/m in mean absolute deviation. This step is not generally
valid for even m: the half-turn frequency is parity and q=−1.

## What this does and does not give for sums of terms

Let t be the MOD3 sign, mu=E t, sigma²=1−mu². Suppose
`F=sum_i w_i G_i` approximates t itself in mean-square error ≤epsilon,
where each |G_i|≤1 is measurable with respect to a linear sketch whose
kernel dimension is at least h. For each i, conditional expectation
and Cauchy–Schwarz give
`|E[(t−mu)G_i]| ≤ (4/3) sqrt(M_h)`,
where M_h=(3/4)^(h+1)+(1/4)^(h+1). The centered conditional mean
has norm no larger than the uncentered phase-based bound. On the other
hand `E[(t−mu)F] ≥ sigma² − sigma sqrt(epsilon)`.
Therefore any such approximation with epsilon < sigma² satisfies
`sum_i |w_i| ≥ (sigma²−sigma sqrt(epsilon)) / ((4/3)sqrt(M_h))`.
This lower bound grows exponentially in h if epsilon stays a fixed
amount below sigma². It allows arbitrary cancellation across the terms.
It does **not** bound the number of terms when weights are unbounded,
and does **not** apply merely to correct classification by sign(F):
large magnitudes on errors or small margins on correct rows can
invalidate the needed mean-square or covariance inequality.
