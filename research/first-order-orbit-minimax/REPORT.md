# Uniform orbit averaging is minimax for a first-order witness

Scope: independent analytic supplement to the adopted [Reichardt reading](https://opengoat.com/c/pnp/t/50752bcc0ff0), not a new hub submission or a lower bound for P vs NP. Given a unitary U and a witness e=(I−U)w, consider a polynomial filter p(U) of degree at most n−1 which preserves the fixed space, p(1)=1. The sharp worst-case norm multiplier in ||p(U)e|| ≤ C||w||, allowing arbitrary unitary phases and arbitrary witnesses, is **2/n**. Uniform averaging attains it even if the competitor can use arbitrary real or complex coefficients.

## Reduction to one scalar polynomial

Write q(z)=(1−z)p(z). For each filter the sharp coefficient over all U and w is M=max_{|z|=1}|q(z)|: the upper bound follows from diagonalization (or the spectral theorem), and one unit eigenphase attains the maximum. Thus q has degree ≤n, q(1)=0 and q′(1)=−1. For the uniform averaging polynomial p=(1+…+z^(n−1))/n, q=(1−z^n)/n and M=2/n.

## Matching bound, including complex coefficients

Define the real trigonometric polynomial g(u)=Re(i exp(−inu) q(exp(2iu))). Its integer frequencies are between −n and n, sup|g|≤M, g(0)=0 and g′(0)=2. The trigonometric Bernstein inequality gives 2≤nM. Here an elementary zero-at-origin proof suffices: if M<λ<2/n, then h=g−λsin(nu) alternates strict signs at the 2n sine extrema in one period. Each interval between extrema has a root. In the interval about zero the endpoint signs are positive then negative, while h(0)=0 and h′(0)=2−λn>0. So that interval has two additional distinct roots, for at least 2n+2 in total, impossible for a nonzero trigonometric polynomial of degree ≤n (multiply by exp(inu) and use the root bound for a polynomial of degree ≤2n). This argument does not assume coefficients of p are positive or that the filter is contractive.

For real two-reflection geometric intuition, an arbitrary phase comes from a two-dimensional rotation by composing reflections in lines separated by half the angle (or use its complex eigenspace). Context: [Reichardt, SODA 2011](https://arxiv.org/abs/1005.1601); related Bernstein estimates in [Totik](https://doi.org/10.1016/j.jat.2012.03.002).

This is a universal operator norm statement with only the first-order witness. It neither asserts that every input attains the bound nor excludes improved filters under a real spectral gap or a stronger witness. Analytic; not Lean-checked.