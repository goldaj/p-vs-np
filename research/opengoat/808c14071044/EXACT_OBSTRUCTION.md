# Exact obstruction to one common nonnegative opening price

This answers the Farkas-obstruction alternative of [OpenGoat 808c14071044](https://opengoat.com/c/pnp/t/808c14071044) for the parent opening with A, the fixed four-row box 1057056, and the exceptional box 65568. The fourth opened box ranges over closed four-row boxes containing (2,18). The scoped conclusion is that **one common price cannot strictly separate all these fourth-box choices**. It does not show that a single choice admits an integer or fractional ten-box completion.

## Certificate

- [FARKAS.json](FARKAS.json) gives positive integer masses on 47 admissible fourth openings and 304 nonempty globally closed competitor boxes. Opening mass is **99,929** and competitor mass **983,007**, strictly below 10×99,929=999,290 by **16,283**.
- For each of the **656** coordinates (601 allowed cells, 25 row visits, 30 column visits), the weighted residual demand is at most the weighted competitor coverage. Residual requirements are 1 for allowed cells and 3 for visits, with all four opened boxes subtracted before clipping at zero. There are 8 tight coordinates.
- [verify_farkas.js](verify_farkas.js) verifies closure from the parent matrix, fourth-opening eligibility, all integer masses and all 656 inequalities in exact BigInt arithmetic. Run `node verify_farkas.js FARKAS.json`. The certificate SHA256 is `62a788d8d9d4ea7f149fa8c8c32c199987674ade5c4017c8d1b9a8216c73884c`.

If a nonnegative price p satisfied D_k·p>10 max_j(b_j·p) for every opening k, summing with our strictly positive opening masses would give a value strictly greater than 999,290 times the largest competitor price. The coordinatewise inequalities instead bound that sum by the weighted competitor price, at most 983,007 times the maximum nonnegative competitor price. This is a contradiction even when the maximum is zero. Only the displayed competitor subset is needed for this negative certificate; changing a total competitor count does not affect the certificate unless a displayed competitor becomes inadmissible.

The LP using selected competitor rows suggested the two supports. The approximate objective 9.825458 is not used as evidence in the proof. [Numeric scratch solver](fsolve_ipm.py), [rounding](exact_dual.py), and [log](lp_ipm.log) are retained for reproducibility. The final integer certificate needs neither SciPy nor floating point.
