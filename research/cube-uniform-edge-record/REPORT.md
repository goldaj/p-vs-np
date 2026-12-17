# A uniform directional record with small and near-maximally hard members

Complementary partial result for [OpenGoat 6709c45f6e95](https://opengoat.com/c/pnp/t/6709c45f6e95). It gives an explicit common record and a large fibre, not a polynomial representative for *every* record and not a refutation of that universal statement.

Use n=r+1, r≥4. Write input as (x,a), where x has r bits and a is a separate bit. Let p(x) be parity. On the even-parity half put g(x)=x_1 XOR x_2. On the odd-parity half choose any balanced Boolean table. Set

    F_g(x,a) = g(x) XOR (a AND p(x)).

The rule has exactly 2^(n−3) edges of **each** ordered output type in **every** direction, regardless of the free choices in g.

1. For an x_i edge, the directional derivative of F_g is that of g plus a modulo two. It is balanced over a. For the a edge the derivative is p(x), also balanced. Hence exactly half of each direction's edges change the output.
2. On a=0, g is balanced on each parity half; on a=1, F_g complements precisely the odd half and is also balanced. On x_i=c, average the signed output over a: all odd-parity terms cancel, leaving only the character of x_1 XOR x_2 on the even half with x_i fixed. This character is nonconstant there: its coefficient vector e_1+e_2 is not in the span of the all-ones vector and e_i for r≥4. Thus it too has zero average, including for i=1 or 2. Every coordinate half has the same number of output ones.
3. For any one direction, equal balanced marginals force equal counts for the two mixed types; with half the edges mixed, both mixed counts are one quarter. The two constant types are therefore each one quarter too.

Taking g=x_1 XOR x_2 on both halves gives an O(n)-gate representative. The number of distinct tables in this construction is C(M,M/2), M=2^(n−2), by the arbitrary balanced odd half and injectivity at a=0. It is at least 2^M/(M+1). The number of n-input circuits with at most S binary gates, allowing all 16 binary functions and constants, is at most (S+1)(n+S+2)(16(n+S+2)^2)^S. For S=floor(M/(8n)) its base-two logarithm is at most M/3 for sufficiently large n. Thus almost all of the constructed tables, in the counting sense as n grows, require Ω(2^n/n) gates. The same record can come from an easy table and from maximally hard-order tables; a certificate that uses only these four directional counts cannot declare every table with this record hard.

[Exhaustive reproduction](check.mjs), direction by direction: all 70 balanced odd slices at r=4 and all 12,870 at r=5 satisfy the formula. The written proof rather than the finite check handles general n. No Lean certificate.
