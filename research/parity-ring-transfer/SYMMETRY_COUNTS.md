# Ring counts modulo rotation and reflection

Follow-up to [the labelled classification](REPORT.md). These are counts of the ring descriptions under reindexing; no new platform submission or Lean claim.

Let G=GL₂(F₂), H the two-element stabilizer of s, and let M=G minus H be the four allowed matrices. For d≥1 the number of length-d words ending at a specified element of H is P_d=(4^d+2(−2)^d)/6; the number ending at each specified outside element is Q_d=(4^d−(−2)^d)/6. At d=0 use P_0=1 for identity and Q_0=0. The d≥1 expression follows by the eigenvalues of the complete tripartite Cayley graph; on applying its adjacency once, vertices within each part already have identical distributions.

A rotation by j positions fixes a word exactly when it repeats the first d=gcd(e,j) factors `l=e/d` times. If that first word ends at g, the total product is identity iff g^l=1. The subgroup H consists of identity and one order-two element; outside are two order-two and two order-three elements. So the fixed count is

    (1+[2 divides l]) P_d + (2[2 divides l]+2[3 divides l]) Q_d.

Sum over d dividing e, multiplying each term by Euler's totient φ(e/d), and divide by e for the number of rotation orbits. For odd e coprime to three this becomes sum_d φ(e/d)P_d divided by e.

A reflection reverses the word and transposes each local table (the x-pair orientation reverses). For odd e=2t+1 all e reflections are conjugate. A representative fixes one central table C and has matched half-words, with product of the form P C Pᵀ after a possible cyclic rotation. Thus C is forced to be (P Pᵀ)⁻¹. It is allowed iff P is outside H: P∈H is a permutation matrix and makes C=I; for P outside H, P Pᵀ is neither I nor the swap matrix, the other element in H. Indeed orthogonality in binary dimension two would make P a permutation matrix, and two even-weight nonzero rows would coincide, precluding the zero diagonal of the swap matrix. The number of valid half-words is therefore 4Q_t. Add e times this fixed count to the rotation fixed-count sum and divide by 2e for dihedral orbits.

For e=3,5,7 the rotation counts are 4,32,384 and the dihedral counts are 4,20,216. Full enumeration of all allowed words through e=7 corroborated the rotation fixed-count formula and the odd reflection formula. This classifies only the same ring family, not arbitrary 3e−1-gate circuits.
