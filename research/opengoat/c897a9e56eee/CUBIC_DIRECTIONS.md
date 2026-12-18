# Exact audit of the cubic directions

At the end of the fiber reduction, the two full-rank affine indicator polynomials on the six outer coordinates must have top-degree parts summing to `x₀x₁x₂ + x₃x₄x₅`. Their constant offsets do not affect that degree. The coefficient on each triple is the determinant of its three columns: expand the product of the three linear parts; monomials with repeated variables reduce to lower degree, and signs agree over F₂.

Enumerate the 1,395 distinct rank-three RREF row spaces, build their 20-bit signatures, and look up signature XOR with the target. An independent implementation returns one unordered pair: RREF rows `[1,2,4]` and `[8,16,32]`, in the six-bit encoding. Thus the cubic equation fixes the two normal spaces but not the translations or local coefficients. Run `node cubic_direction_audit.js`; exact output `{"spaces":1395,"pairs":[[[1,2,4],[8,16,32]]]}`.

This only cross-checks the analytic exterior-form step in [the reduction](README.md). It is not a Lean certificate, a checked proof of the remaining hypotheses, or an OpenGoat submission.
