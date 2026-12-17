# Easy-hard collision for all pair probes at bounded Hamming distance

Independent follow-up to [the directional finding](REPORT.md). This is a written construction, not a second OpenGoat submission and not a Lean certificate.

Fix k≥1 independent of the input length. Choose a binary matrix H with r columns such that any nonempty sum of at most k distinct columns is nonzero. A greedy construction needs at most 1+ceil(log₂(sum_{j=0}^{k−1} C(r−1,j))) rows: before adding each column, forbid the sums of at most k−1 previously chosen columns (including zero). Row reduction and deletion of dependent rows retain the property; assume H has full row rank h=O(k log r). On n=r+h+2 bits define, for every Boolean table g on r bits,

    F_g(x,a,b,c) = g(x) XOR (a dot Hx) XOR b XOR c.

The following entire record is independent of g: for every nonzero XOR shift w of weight at most k, take ordered output pairs along all pairs z,z XOR w, orienting them by requiring any chosen flipped coordinate of z to be zero. Count the four types separately. Both endpoint outputs are balanced in each such orientation, because fixing one coordinate leaves at least one of the two uncoupled parity bits b,c free for each marginal. Write the shift as (u,v,β,γ). Its derivative is

    D_u g(x) XOR (a dot Hu) XOR (v dot Hx) XOR (v dot Hu) XOR β XOR γ.

If u is nonzero, its weight is at most k, so Hu is nonzero and the derivative is balanced over the full domain. If u=0 but v≠0, full row rank implies v times H is nonzero, so the derivative is balanced over x. A derivative is invariant when the endpoint is shifted by w, so its counts on the oriented half equal half the full-domain counts, even when the orientation fixes a variable used in the balancing argument. If u=v=0, the derivative is the known constant β XOR γ. The two marginal counts and derivative count determine all four ordered counts. Hence all F_g give exactly the same record, while g=0 has a polynomial-size circuit and can serve as its representative.

The map g ↦ F_g is injective by setting a,b,c to zero. Consequently the fibre contains 2^(2^r) elements, almost all requiring Ω(2^r/r) gates by the same counting argument as the original finding. Since n=r+O(k log r), this is 2^n divided by a polynomial in n when k is fixed. Bounded-distance pair counts, even taken in every direction and with exact orientation, cannot separate the easy witness from hard members of this fibre. The argument does **not** address tests that record joint patterns of three or more endpoints or conditional counts on several input coordinates.
