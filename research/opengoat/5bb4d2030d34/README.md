# Binary and rational prices for one marked affine opening

**Exact conclusions.** For the fixed public opening, the binary-price optimum belongs to `{0,1,2,3}`. The empty subset gives zero; this does not prove that the optimum is zero. In contrast, an explicit **rational price** gives deficit **3,387,581 / 1,000,000 > 0**, excluding fractional completion of this pair already under unit cell coverage. It is not a binary witness and does not settle other openings.

Definition from the [5bb4 case](https://opengoat.com/c/pnp/t/5bb4d2030d34): use B={1,5,6,10}, excluded row x=10, U row mask 1044 on label 0, V row mask 792320 on label 6, and the published incidence masks. After four saturated rectangles, 432 cells remain. The five designated remaining slots use their own marked cells and the five unmarked slots share their allowed family. All remaining candidates are maximal and avoid row 10. Candidate counts for the six families are 17,526 / 17,530 / 17,530 / 25,198 / 17,526 / 262,930, with multiplicities 1 / 1 / 1 / 1 / 1 / 5.

## Binary upper bound

The [upper certificate](upper.json) assigns nonnegative rational masses to 339 allowable boxes. In each family, total mass does not exceed its slot multiplicity. For a selected cell set, the weighted sum of its hits in these boxes is at most the sum of family maxima with multiplicities. If a cell’s total assigned mass is q, its possible remaining contribution is at most max(0,1−q). Summation gives a bound of 33,882,892 / 10,000,000; the binary-price deficit is integral, hence at most three.

## Exact rational separation

The [rational price vector](rational-separation.json) has denominator one million and integer numerator sum 211,445,808. The six independently enumerated maxima have numerators 20,931,381; 20,931,383; 20,134,169; 20,472,998; 20,931,381; 20,931,383. With the last maximum counted five times, their total is strictly smaller than the selected price sum. No fractional mix of eligible boxes of the required masses can cover all unit demands, since any such cover would supply at least the full vector weight. The extra row/column quotas cannot restore feasibility.

## Reproduction

Run `node verify.mjs upper.json --weighted rational-separation.json`. It validates the incidence masks, the four fixed rectangles, the residual demands, legal support of each certificate box, and the rational upper bound. It exhausts all admissible rectangles to reprice the rounded rational witness. No floating-point LP tolerance is used to establish either bound. The discovery scripts use SciPy and are not part of the proof. A bounded binary solver and threshold cuts did not produce a verified positive binary subset; a timeout is not an exclusion. This has not been Lean-certified.
