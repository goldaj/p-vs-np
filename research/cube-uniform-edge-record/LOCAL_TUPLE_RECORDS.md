# Exact collisions for bounded-radius multi-point tests

Follow-up to [directional records](REPORT.md) and [pair-shift records](LOW_RADIUS_SHIFTS.md). This is a written supplement, not sent as another OpenGoat finding and not Lean-certified.

Fix integers d,k≥1 and ℓ≥0. Consider records that count the full ordered output pattern on at most d preselected XOR translates of a common input, each translate differing from the common input in at most k coordinates. Optionally a record restricts the common input to specified values on at most ℓ coordinates. The choice of translates and conditioning may vary from one record to the next. There are an explicit polynomial-size table and many exponentially hard tables with **identical** records for all such tests.

## Construction

Let the data consist of r bits x. Greedily choose a binary syndrome H with h=O(k log r) rows, no nonempty sum of at most 2k columns zero, as in the pair-shift report. Identify its coordinates with elements of GF(2^h), and select a fixed nonzero binary linear functional λ of that field (one binary coordinate is sufficient). Let a be d field coefficients, each bit encoded as the XOR of ℓ+1 seed bits. Define

    P_a(T) = a_0 + a_1 T + ... + a_(d−1) T^(d−1)
    F_g(x, seed) = g(x) XOR λ(P_a(Hx)).

The full input length is n=r+d h(ℓ+1), with g any Boolean table on r bits. The easy representative has g=0. Computing Hx, the effective seed, and the degree-bounded polynomial uses a polynomial number of binary gates: field addition is bitwise XOR and multiplication uses polynomial multiplication and reduction modulo a fixed irreducible polynomial.

## Exact joint counts

Fix one test and condition on the data x in its common input. At a translated endpoint j the data address is x+u_j. Distinct shifts of the data bits produce distinct tags H(x+u_j), since their pairwise differences have weight at most 2k. Translate offsets in the seed bits become deterministic coefficient offsets δ_j under the XOR encoding. Thus the endpoint's masked bit is

    g(x+u_j) XOR λ(P_a(H(x+u_j))) XOR λ(P_(δ_j)(H(x+u_j))).

After fixing any allowed seed coordinates, each effective seed bit still contains a free physical bit not used by another effective bit. The common coefficients a are therefore independent uniform field elements. Evaluations of a random degree-<d polynomial on at most d distinct tags are uniform independent field elements by the corresponding Vandermonde rank. Applying λ gives independent fair bits, one per distinct data address. Endpoints sharing an address share its fair bit and have only their deterministic seed-offset differences. Adding the same g(x+u_j) to an address group leaves its independent fair bit uniform. This proves equality of full tuple distributions for each fixed allowed x, hence equality of exact counts on any of the stated conditioning slices. It works for repeated translates as well.

## Size separation

Reading the all-zero seed recovers g, so the common fibre contains 2^(2^r) distinct tables. Direct binary-circuit counting gives Ω(2^r/r) gates for almost all of them. For fixed d,k,ℓ this is 2^n divided by a polynomial in n, versus a polynomial-size g=0 representative. This does not claim that every realizable local record has a small representative. It shows that strengthening the original counts to bounded-radius joint patterns of any fixed arity, even with bounded input conditioning, still leaves explicit records shared by both easy and very hard tables.
