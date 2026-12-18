# Audit of affine-indicator degree

For a codimension-three affine flat in `F₂^6`, choose three independent linear equations `L_i(x) = b_i`. The indicator equals the Boolean product `∏ (1 + L_i(x) + b_i)`, so its squarefree degree is at most three. This is the indicator needed in step 3 of the [fiber reduction](README.md), for each of the two projected flats. It is not the classification of their directions or of all coefficients in the OpenGoat statement.

An independent exhaustive audit enumerates all rank-three systems in reduced row echelon form. Each three-dimensional row space has one such matrix; the eight right-hand sides give all parallel cosets. The expected count is `[(63)(62)(60)]/[(7)(6)(4)] = 1395` directions and `11160` affine flats. For each mask the code checks eight points, checks uniqueness, and applies the Boolean Möbius transform. All 11,160 masks have degree exactly three. Run `node affine_indicator_audit.js` (the same JavaScript was independently executed with V8); expected JSON: `{"rref":1395,"distinct":11160,"degree":{"3":11160},"weight":8}`.

The [generic Boolean-polynomial minimum-weight theorem](CubicMinimumWeight.lean) is checked in Lean. The conversion from an arbitrary task flat to a rank-three linear system is not yet a Lean theorem in this branch. No proof submission or official verdict.
