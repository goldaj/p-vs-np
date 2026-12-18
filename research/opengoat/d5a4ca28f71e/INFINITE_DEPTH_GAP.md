# Infinite gaps between product-weighted and unrestricted depth certificates

This generalizes the [17-pair instance](DEPTH_CERTIFICATE_GAP.md) of the paired-threshold task. It is an analytic appendix on GitHub, not a second venue submission or a Lean certificate.

Let n=k=T. Rejected types are exactly (s,0), 0≤s≤n−1. The top crossing star has squared entries 2n and 2(n−1), so the unrestricted squared singular value is 4n−2. Every other component is a single edge of square ≤2(n−2).

Let A=accept, and let t=a0*a2/a1² in its product weights. Normalize the accepted all-singleton orbit to have squared mass 1. The accepting types with exactly n one-bits have at least the three squared masses 1, B t, C t², where B=n(n−1)/4 and C=n(n−1)(n−2)(n−3)/64. The first two are the top star's accept endpoints, and the third has no crossing. Write r=C/B². An arbitrary rejected vector can only increase the optimizing power, and the top contribution per unit of these three masses is at most

    (sqrt(2n) + sqrt(2(n−1)B t))² / (1 + B t + C t²).

The tangent inequality t² ≥ t/B−1/(4B²) gives a denominator at least (1−r/4)+B(1+r)t. Cauchy–Schwarz bounds the quotient by

    2n/(1−r/4) + 2(n−1)/(1+r).

For n≥17, r≥105/544 and r<1/4: each factor in r = ((n−2)/n)((n−3)/(n−1))/4 is increasing. Therefore the displayed sum is at most (32/15)n+(1088/649)(n−1)<4n−4; the last difference is (1852n−22620)/9735>0. The other components do not increase that upper bound. Letting the singleton weight grow on both sides isolates the orbit edge of square 2n. It follows that for each n=2^m+1, m≥4, the best rounded product-weighted certificate of KW depth is exactly m+2, and the unrestricted certificate is m+3. This compares **certificates**, not actual protocol depths.

## Exact scalar objective for further work

Normalize accepted per-pair classes to (a,1,b) and rejected to (1,q,irrelevant). Put x=sqrt(a), y=2sqrt(q), z=sqrt(b). Then

    acceptance mass A = (x²+2+z²)^n − (x²+2)^n + 2^n,
    rejection mass  B = (1+y²/2)^n − (y²/2)^n,
    weighted edges   E = n[z·y((x+y)^(n−1) − y^(n−1)) + 2y^(n−1)].

The first edge term counts the single-to-double flips on every rejected type, subtracting the all-singleton type; the second counts zero-to-single flips in the s=n−1 type. Thus the exact product supremum is sup E²/(A B) over positive x,y,z, with zero weights included by limits whenever the quotient exists. Determining the exact optimum in leaf-count units remains open here.
