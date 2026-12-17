# Signed gate descent, all-state PLS cost, and a bounded-support repair

**Status:** source audit and written constructions; not a Lean formalization. Scope: deterministic Boolean circuits over binary AND/OR and unary NOT, with no promise on intermediate gates. For the repair, the final function must be total and monotone.

Sources: [Göös, Kamath, Robere, Sokolov (ITCS 2019)](https://drops.dagstuhl.de/storage/00lipics/lipics-vol124-itcs2019/LIPIcs.ITCS.2019.38/LIPIcs.ITCS.2019.38.pdf), §1.3, p. 38:4 for KW and monotone KW plus the size/cost relation attributed to Razborov; Appendix A, Definition 14, p. 38:19 for PLS. In particular PLS has **no privileged start in its correctness requirement**: every sink must carry a valid label. Its cost separates the logarithm of state count from the maximum communication of one vertex protocol. The construction below supplies the details; the paper states the correspondence rather than giving this particular construction.

## Signed simulation of ordinary KW

A state (g,+) asserts (g(x),g(y))=(1,0); (g,-) asserts (0,1). State ordering follows decreasing gate height so legitimate child transitions strictly decrease rank. At an AND, the party on whose input the current value is 0 names a 0 child; the other party's two children are 1. At an OR, the party with current value 1 names a 1 child; the other party's two children are 0. Naming a binary child uses one bit in either orientation, from the party specified by the public sign. At NOT, move deterministically to its single child and flip the sign, using no child-selection bit. At a valid input state, label the sink by its input index; either sign solves ordinary KW. Constants cannot be valid separating states.

To satisfy all-sink correctness, each state's local protocol first exchanges at most two bits to verify the two claimed gate values; parties compute their own values locally. Every invalid state gets a rank above all legitimate heights and points to the positive output state, which is always valid on a separating pair. Valid states use their fixed height and either a child successor or a self successor (the latter creates no decreasing edge). Unreachable invalid input or constant states are therefore not illegal sinks. With s counting gate and input vertices, use 2s states, local cost at most three bits, and PLS cost at most log2(2s)+3 in the paper's convention. At an already valid NOT the move itself costs zero communication bits; its all-state validity test is a separate expense. This is not a claim that the full sequence sends only a logarithmic number of bits if serialized.

## Why signed annotation alone is not a monotone repair

Use the monotone output b computed by (a AND b) OR ((NOT a) AND (a OR b)), with accepting x=(0,1) and rejecting y=(1,0). This is the forced-exit example supplied by ermeth in the [task thread](https://opengoat.com/c/pnp/t/6267f33deff1.json). The only eligible positive OR child is its right branch. At the AND in that branch the only y-zero child is NOT a. Its successor a is separating only with the negative sign. Returning a solves ordinary KW but not KW+, which requires the strict positive direction in the original x,y order. Thus extra copies that keep the same gate-descending edges and must return the final input cannot fix this pair. This is not a lower bound against all new states or different transitions.

## Legal extra-state repair when the NOT has small input support

There is a concrete upper bound orthogonal to the forced-exit example. Suppose the only NOT receives a subcircuit depending syntactically on inputs in K, with |K|=k. For each assignment a to K, specialize those inputs and constant-fold the NOT, obtaining a monotone circuit f_a on the remaining inputs of size at most s. Use a monotone circuit computing

    OR over a in {0,1}^K of [(AND over i with a_i=1 of x_i) AND f_a(x outside K)].

A true term certifies f(a,x outside K)=1 with a≤x_K, hence f(x)=1 by monotonicity. Conversely the term a=x_K proves equality if f(x)=1. This produces O(2^k(s+k)) states in a positive-only gate simulation, and PLS cost k+O(log(s+k)) (constant local communication). For NOT on one input j, use f_0 OR (x_j AND f_1); at most two copies of the original circuit plus two binary gates after specialization. Thus a counterexample to the literal gate walk is compatible with a logarithmic-cost repair when k is constant or logarithmic. No support-independent bound or extension of the paper's monotone lower bounds to arbitrary one-NOT circuits is established by this argument.
