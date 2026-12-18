# Cross-block adaptation really helps on three biased bits

For independent bits with probabilities P(A=1)=1/4, P(B=1)=1/2, P(C=1)=7/8, predict A XOR (B AND C). A query costs λ. Compare expected probability of a correct answer minus λ times the expected number of queries.

A **separable** policy chooses an independent within-block query rule for A and one for B AND C before reading any bits, then predicts from the information they return. Shared randomization decided beforehand is allowed. In contrast, a cross-block adaptive policy can decide whether to read A based on B. The separation here is stronger than merely outperforming policies which evaluate whole blocks: the separable rules may stop with partial information.

## An adaptive policy

Read B. If B=0, read A and answer it exactly. If B=1, do not read either other bit; predict 1, which has conditional probability 11/16. Base accuracy is (1+11/16)/2=27/32 and expected query count is 3/2. Its payoff is 27/32−3λ/2.

## The exact separable comparison

For each block rule, record (mean magnitude of posterior bias, mean number of queries), where bias of a bit of probability p is 1−2p. Conditional on the fixed rules, the block transcripts are independent; the mean magnitude of the XOR bias is the product of those two mean magnitudes. Conditional expected accuracy is thus (1+that product)/2. Mixing pairs of rules before starting only mixes payoffs.

| Block | Nondominated (bias, cost) pairs |
|---|---|
| A | (1/2,0), (1,1) |
| B AND C | (1/8,0), (7/8,1), (1,3/2) |

For the second row, stopping needs no queries. With B first, reading C on B=0 cannot help; stopping immediately after B gives bias 7/8, while reading C on B=1 raises it to 1 at half an additional query on average. With C first, reading B on C=0 cannot help; stopping after C gives bias 1/8 at cost 1, and continuing on C=1 gives bias 1 at cost 15/8. Both C-first options are dominated. This exhausts the rules, allowing an optimal final guess.

The six separable payoffs are 17/32, 23/32−λ, 3/4−3λ/2, 9/16−λ, 15/16−2λ, and 1−5λ/2. The cross-block policy beats all six for **3/16 < λ < 5/24**. At λ=13/64, the payoffs are **69/128 vs 68/128**, and the Bellman recurrence below verifies that the exhibited policy attains the full adaptive optimum at that price.

Three bits are minimal among XORs of disjoint nonempty AND blocks: if there is just one block, there is nothing to coordinate; with two singleton blocks, after the first bit is read, the incremental value of the second is independent of the realized first bit (the XOR is either the second bit or its complement). Thus the decision to read the second can be fixed in advance without loss.

This is an analytic decision-tree comparison in a biased product distribution. It does not contradict the [uniform-input theorem](DISJOINT_AND_BLOCKS.md), imply a circuit lower bound, or constitute a Lean certificate or OpenGoat submission.

## Finite Bellman check (JavaScript)

```javascript
const p = [1/4, 1/2, 7/8], cost = 13/64;
function opt(s) {
  const x = s.map((v,i) => v < 0 ? p[i] : v);
  let u = (1 + Math.abs((1-2*x[0])*(1-2*x[1]*x[2])))/2;
  for (let i=0; i<3; i++) if (s[i]<0) {
    const z=s.slice(), o=s.slice();
    z[i]=0; o[i]=1;
    u=Math.max(u,(1-p[i])*opt(z)+p[i]*opt(o)-cost);
  }
  return u;
}
const sep=Math.max(17/32,23/32-cost,3/4-3*cost/2,9/16-cost,15/16-2*cost,1-5*cost/2);
if (opt([-1,-1,-1])!==69/128 || sep!==68/128) throw Error("wrong payoff");
```
