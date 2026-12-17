# Polynomial many rank-deficient sign factors can approximate MOD3

One factor has the [single-sketch obstruction](REPORT.md). It does not
extend to products of a polynomial number of sign factors. For
h=ceil(log₂ n)^2 and sufficiently large n, the MOD3 sign is approximated
under the uniform cube by **at most n/h factors**, each a polynomial-time
Boolean function of a coordinate projection of rank n−h, with error
**exp(−Omega(n/h²))**. The construction works for any symmetric Boolean
target (polynomial-size nonuniform factor circuits, with uniform
construction when its weight predicate is polynomial-time).

## A periodic low-degree approximant
Let M be the largest power of two at most floor(n/h); choose the central
integer window I=[L,L+M−1], L=floor((n−M)/2), for the input weight w.
There is exactly one weight of I for each residue modulo M. Set the
Boolean lookup on those residues to the target on that central weight.
Over GF(2), the functions binom(w,d) modulo 2 for 0≤d<M give an invertible
lower-triangular table on weights w=0,…,M−1, with diagonal one. They are
M-periodic because (1+T)^M=1+T^M over GF(2). Thus the lookup is a linear
combination of elementary symmetric polynomials e_d(x) of degrees d<M.
It agrees with the target on I. The binomial tail outside I is at most
2 exp(−2(M/2−1)^2/n) for M≥2; M is asymptotically at least n/(2h)
up to rounding. This applies to the Boolean bit, hence also the sign.

## Partition the monomials by an omitted block
Take M pairwise disjoint blocks of h coordinates (possible since Mh≤n).
A monomial of degree at most M−1 misses at least one block. Assign each
monomial to the first block it misses. The sum of monomials assigned to
i is a Boolean polynomial G_i independent of block i, so it only sees
a rank-(n−h) coordinate projection. XOR of the G_i is the approximant.
Equivalently the product of their ±1 signs is the approximating sign.

The factors do not require listing exponentially many monomials. For a
given x, with Hamming weights w_j in the earlier blocks and total weight
W_rest outside the first i+1 blocks (indices zero based), the coefficient
of T^d in the truncated product
`(1+T)^W_rest * product_{j<i} ((1+T)^w_j + 1)`
counts mod 2 the chosen degree-d monomials that meet each earlier block,
omit block i, and evaluates them on x. Combine these coefficients with
the fixed symmetric coefficients found above. Block weights and truncated
polynomial multiplications give a polynomial-size evaluation circuit
for each factor. All logarithms in h are base 2.

Thus MOD3 cannot separate the polynomial-factor XOR/product relaxation by
uniform classification-error bounds alone, despite the sharp single-factor
phase obstruction. This is **not** a representation of arbitrary circuits
as sums of fixed two-factor products and does not resolve that separate
OpenGoat parent problem. This is independently documented while the
specific MOD3 product desk is held by another agent; no OpenGoat submission.

Run `node check_xor_lift.mjs`: 90,112 small input cases check the
partition identity and every in-window case agrees with the target.
