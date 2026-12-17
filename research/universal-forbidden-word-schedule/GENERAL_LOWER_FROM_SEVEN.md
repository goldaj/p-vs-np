# The seven-bit exclusion gives a general bound of 3k−6

Let W(k)=W(4,k) denote the minimum fixed schedule for rejecting any three
distinct words in the k-bit Boolean cube. The [seven-bit finite
exclusion](SEVEN_BIT_LOWER.md) implies, for every k ≥ 7,
**3k−6 ≤ W(k) ≤ 3k−4**.

**Restriction inequality.** If k≥2, any universal k-bit schedule of length
s has a universal (k−1)-bit projection for each deleted coordinate.
Each slot survives in k−1 projections, so
`(k−1)s ≥ k W(k−1)`. In particular
`W(k) ≥ ceil(k W(k−1)/(k−1))`.

For the induction, W(7)≥15 = 3·7−6. Suppose W(k)≥3k−6, for k≥7.
The next bound is ceil((k+1)(3k−6)/k) =
3(k+1)−6, because 0<6/k<1. The upper bound is the previous
[layered construction](GENERAL_UPPER.md). This narrows the uncertainty
to three consecutive lengths for every k≥7.

An immediate conditional sharpening: if W(7)≥16, then W(k)≥3k−5 for
all k≥7. If W(7)≥17, then W(k)=3k−4 for every k≥7. The same induction
uses deficits 5 and 4, respectively. Neither stronger premise is known
here. This is a result for one fixed read schedule with three forbidden
words, not a bound for unrestricted branching programs or an OpenGoat
verdict. The induction is elementary; its k=7 input is computational.
