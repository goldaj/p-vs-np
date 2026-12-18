# Exact expected-query frontier for uniform Boolean inner product

Let (f_n(x,y)=\bigoplus_{i=1}^{n} x_i y_i) on independent uniform (x,y\in\{0,1\}^n). Count expected distinct input queries, averaged over both the random input and independent algorithm coins. Write δ for success probability minus 1/2. For n≥1, the exact optimum mean is
```
0,                                               δ ≤ 2^(-n-1),
(3n/2) (δ - 2^(-n-1)) / (1/2 - 2^(-n-1)),        otherwise.
```
This is a distributional expected-cost result, not a worst-case randomized depth statement or an FBDD size lower bound.

## Bellman certificate

For a fixed prefix, only r untouched pairs and s open pairs whose known bit is 1 matter. Resolved contributions flip the preferred label but do not change the attainable advantage. Unread bits of a pair whose first bit was 0 cannot inform the output; reading one is no better than an independent random coin. A fresh query moves to (r−1,s) or (r−1,s+1) equiprobably. Closing an open pair moves to (r,s−1). Stopping gives advantage zero if s>0; otherwise it gives a=2^(−r−1), since every untouched AND has bias 1/2.

For query price λ≥0, the optimum of advantage minus λ times mean query cost is exactly
```
V(r,s) = max(0, 2^(-r-1) - λs, 1/2 - λ(3r/2+s)).
```
The three achievable policies are stopping without advantage, clearing the s open pairs and using majority on the untouched pairs, and exact evaluation. To prove no better first move exists, induct on 2r+s. Stopping and closing an open pair respect the envelope. For a fresh query set (U=\max(2a,1/2-3λ(r-1)/2)). The Bellman candidate is
```
-λ + (max(0,U-λs) + max(0,U-λ(s+1)))/2 .
```
If its second max vanishes, its first max is at most λ, so the move does not improve over zero. Otherwise the value is (U-λ(s+3/2)). When U is the exact-continuation value, this is exactly the third branch of the envelope. When U=2a and r≥2, the defining inequality for U implies λ≥2a/3: indeed ((r+1)a≤1/2). Thus (2a-λ(s+3/2)≤a-λs), the second branch. For r=1, U=1/2 and the exact-continuation calculation applies. If r=0, stop or clear the open pairs. This also covers algorithms randomized at any point, because averaging next moves cannot improve a linear objective.

At (n,0), choose the price where the constant-majority and exact-evaluation lines meet. The Bellman bound then gives the claimed lower frontier. Mixing constant majority with exact pairwise evaluation attains every point on it. Exact pairwise evaluation opens every pair and closes it precisely when the first bit is 1, hence mean 3n/2.

## Evidence and limits

`node verify.mjs` evaluates the recurrence using integer-scaled arithmetic for 6,000 (n, λ) cases and compares the initial state against the two candidate lines. The proof above establishes the exact result for all n and λ; the finite checks do not replace it. The model is deliberately uniform and counts mean queries, so no search for a P vs NP consequence is implied. No Lean certificate or OpenGoat submission is claimed.
