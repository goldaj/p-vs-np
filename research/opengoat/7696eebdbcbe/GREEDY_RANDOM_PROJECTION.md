# Adaptive lower bound improved to 7.5%

In the model of 5n independent uniform unordered triples with replacement, with high probability there exists a half-set W protecting at least floor(0.075n) of its vertices from private triples. This strengthens the seed-degree 5.66% lower bound in the original report. The 25.1% upper bound is unchanged. This analytic proof was not checked in Lean and is not an OpenGoat submission.

Fix a seed D of size floor(x n), x=0.075, independently of the triples. The eventual W is adaptive. Sample a Poisson(5.001 n) number of triples from an infinite independent sequence. With probability tending to one this includes the first 5n. Extra triples only make protection harder.

Project triples with exactly one seed to their complementary unordered pairs, as in FIXED_SEED.md. On N=n-|D| vertices this is an independent-edge graph: the number of triples projecting to any pair is Poisson with mean 5.001 n |D|/choose(n,3), and different pair counts are independent by Poisson splitting. Its edge probability p_N satisfies N p_N → c = 30.006 x(1−x) = 2.08166625.

Run the greedy independent set in any deterministic vertex order. Reveal only edges from the current vertex to earlier vertices, and let K_i be the number accepted among the first i. The next acceptance probability conditioned on the past is (1−p_N)^K_i, which equals exp(−c K_i/N)+o(1) uniformly in K_i. The increments minus these probabilities are martingale differences bounded by one; Azuma and a union bound give maximum absolute partial sum o(N) in probability. For completeness, if e_i is the difference of K_i/N from the ODE solution at i/N, the summed recursion gives |e_i| ≤ max martingale fluctuation/N + o(1) + (c/N) sum_{j<i}|e_j|, by uniform drift convergence, bounded local Euler truncation error and Lipschitz bound c. Discrete Gronwall gives max |e_i|→0 in probability.

The ODE y'=exp(−c y), y(0)=0, has y(1)=log(1+c)/c. Consequently the independent set I has size divided by n converging in probability to (1−x)log(1+c)/c = 0.5001090630597… > 1/2. Then W=[n] minus I has size below n/2, contains D and protects all its vertices in D (the complement of I in the projected graph is a vertex cover). Filling W to floor(n/2) cannot destroy protection of D. The proof does not condition projected edges on a seed chosen after observing clauses.

The small strict margin is an asymptotic statement, not an assurance at any particular finite n. The baseline fixed-half protection limit remains about 1.18%; only the protected seed, not W itself, was fixed in this construction.
