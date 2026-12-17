# Eight-class F9 obstruction: a small linear certificate

This certifies the specific projected layout in [F9_FIBER_OBSTRUCTION.md](F9_FIBER_OBSTRUCTION.md), not all eight-piece layouts. Use the same class order and phase convention. In a tight fiber, each of its four incident quadrics must contribute a distinct exponent in Z/4. Let p_rj be the base phase at projective ratio r in class j and let s_j be the chosen scale phase. The four outputs are then p_rj − s_j. Their first character sum must vanish because 1+i−1−i=0.

Set z_j=i^(−s_j). Each tight fiber supplies a homogeneous equation over the Gaussian integers: sum of i^p_rj z_j over incident j equals zero. The eight rows (1,4), (1,5), (1,7), (1,8), (2,4), (2,7), (2,8), and (3,8), in the checker field encoding, form a square matrix with determinant exactly 16. The checker derives the coefficients from the original field equations and uses a signed permutation expansion over Gaussian integers. Thus the only complex solution of these eight equations is z=0. This contradicts every z_j being a fourth root of unity.

This avoids enumerating possible scale assignments to exclude this layout. It does not derive the previous best covered size (208/256), which remains an enumerated quantity. In a general phase group the same argument applies to a nontrivial character on tight fibers, with rank tested over the appropriate cyclotomic field. A deficient matrix does not imply a lift. No formal Lean or OpenGoat verification is claimed.

Reproduce with `node check-f9-first-harmonic.js`.
