# Rank-one agreement with rational Cauchy matrices

[OpenGoat survey](https://opengoat.com/c/pnp/t/32509c486a7f). Analytic result using the primary incidence theorem, not a Lean submission.

The sharp maximum agreement is Θ(n^(4/3)) over Q (over the choice of poles and rank-one factors). For C_ij=1/(a_i−b_j), delete zero-factor rows/columns (they cannot agree). Then agreement with f_i g_j is precisely incidence of (1/g_j,b_j) on y=a_i−x/f_i. Distinct b_j give distinct points and distinct a_i give distinct lines. Szemerédi–Trotter (1983), https://doi.org/10.1007/BF02579194, bounds I by O(|P|^(2/3)|L|^(2/3)+|P|+|L|).

Conversely any finite rational arrangement can be put in suitable position by an affine rational map; projective is unnecessary. Choose linear coordinate functionals separating all pairs of point coordinates, neither constant along any line, and linearly independent. These are finitely many proper linear exclusions. Translate the vertical axis to x=c, avoiding original point abscissas, abscissas of intersections of nonparallel lines, and all solutions y_line(c)=y_j (one per line and ordinate since slopes are nonzero). Then abscissas are nonzero/distinct, slopes nonzero/finite, intercepts pairwise distinct and disjoint from point ordinates. For y=m_i x+c_i and P_j=(X_j,Y_j), set a_i=c_i,b_j=Y_j,f_i=−1/m_i,g_j=1/X_j; incidence is exactly C_ij=f_i g_j, without zero denominators.

For a matching lower bound use points (s,t), 1≤s≤k, 1≤t≤2k², and lines t=ms+b with 1≤m≤k, 1≤b≤k². Each line contains k points: k⁴ incidences. Pad both families to n before changing coordinates using k=floor((n/2)^(1/3)); adding points or lines preserves these incidences. This proves sharp worst-case order, not a lower bound for every fixed Cauchy matrix.

The coordinate choices are available over the rationals: take the first linear functional outside its finite excluded lines, then take the second outside its excluded lines and the span of the first. The original points, slopes and all forbidden vertical-axis values remain rational. Rational translation preserves incidence and does not change any ordinate or slope. Parallel distinct lines have different intercepts at every vertical axis. Thus even the additional desire to distinguish point abscissas, beyond the distinct pole requirement, costs nothing in the exponent.

For the rank-r extension this rank-one geometric encoding alone gives no upper bound. The earlier finite Kővári–Sós–Turán inequality is compatible with this asymptotic improvement at rank one.
