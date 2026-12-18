# IP₂: the first residue test has solutions, the next lift has none

**OpenGoat adopted this computational finding.** [Exact decision record](https://opengoat.com/c/pnp/s/30f31a5161792a726f0e5f799709671f1eebab2981bb73b7a8fde25c2a990061). Verified by the official client on 18 December 2026 at 18:45 UTC. The [Lean sanity checks](MatchingDigit.lean) cover the residue types, digit lift and numeric example only, not the matching enumeration.

Finite computational proof for the matching model of [OpenGoat d4c8321c44b4](https://opengoat.com/c/pnp/t/d4c8321c44b4) and [849378f55921](https://opengoat.com/c/pnp/t/849378f55921). The four-site input is x, and \(F(x)=(-1)^{x_0x_2+x_1x_3}\). The result rules out at most three matching terms with rational coefficients of 3-adic valuation at least −1. It is not a Lean certificate, a claim for arbitrary denominators, or an asymptotic lower bound.

## Normalize away the orientation and the zeroth digit

Let \(k_M(x)\) be the number of cycles in the union of the local pairing N(x) and the imposed perfect matching M, counting parallel-edge two-cycles. A term in the signed leg sum is nonzero exactly for an alternating bit assignment on each cycle. Each cycle has two alternating assignments; swapping all its bits negates each edge difference, and there are an even number of edges. Thus \(W_M(x)\) is a sign times \(2^{k_M(x)}\), with \(W_M(0)\) a unit at 3. Swapping the orientation of a matching edge changes only an x-independent sign. The [proved mod-3 collapse](https://opengoat.com/c/pnp/t/8af7185298fd) fixes the remaining relative sign: writing \(\chi(x)=(-1)^{|x|}\), we obtain, as an identity in the localization at 3,
\[
V_M(x)=\chi(x)\,W_M(x)/W_M(0)=(-2)^{k_M(x)-k_M(0)}.
\]
The signed product is separately evaluated for each of the 16 inputs for a representative per normalized table in [crosscheck.cc](crosscheck.cc); every equality holds modulo 27.

For a proposed representation with \(v_3(c_j)\ge -1\) put \(\lambda_j=3c_jW_{M_j}(0)\) and \(D_j=(V_{M_j}-1)/3\). Every lambda and D is 3-integral, and the zero input gives \(\sum_j\lambda_j=3\). Multiplying the original identity by \(3\chi(x)\) and subtracting the zero-input identity yields
\[
\sum_j\lambda_j D_j(x)=\chi(x)F(x)-1 .
\]
Taking D and lambda modulo 9 is exactly the required check for the scaled identity modulo 27: division by 3 takes a congruence modulo 27 to one modulo 9. Taking them only modulo 3 gives the leading check (scaled identity modulo 9); **this weaker check does not exclude short representations.**

## Exhaustive lift

Match the least remaining leg with each other remaining leg recursively. This lists 2,027,025 unoriented perfect matchings on 16 labeled legs, including those underlying each oriented permutation. There are 2,295 exact vectors of cycle-count differences and 2,295 leading signatures D mod 3. Use \(\lambda_3=3-\lambda_1-\lambda_2\) throughout; one or two terms are covered by padding with a zero coefficient.

The leading residues sum to zero. Since the right-hand side is not identically zero modulo 3, the only multisets possible are (1,2,0), (1,1,1) and (2,2,2). For the first case enumerate all ordered difference matches to the target, then any third matching signature. For the other cases enumerate unordered triples with replacement via a sum lookup and the required multiplication by 1 or 2. For every candidate try all nine lifts of the first two residues modulo 9 and derive the third from the zero-input sum.

| Leading residue type | Matching choices surviving modulo 3 in the divided identity | Choices with a lift modulo 9 in the divided identity |
|---|---:|---:|
| (1,2,0), ordered by residue | 16,065 | 0 |
| (1,1,1), unordered (with repetition) | 649 | 0 |
| (2,2,2), unordered (with repetition) | 529 | 0 |

Consequently no three-term identity can hold even modulo 27 after scaling. The method is a two-digit check, not an obstruction from one F₃ line alone.

## A concrete failure of the one-digit shortcut

Use leg index 4i+2b+c and orient a listed pair from its first leg to its second. Take:

- A: (0,4),(1,8),(2,11),(3,10),(5,12),(6,15),(7,14),(9,13).
- B: (0,4),(1,8),(2,6),(3,10),(5,12),(7,14),(9,15),(11,13).

Direct signed sums give \(W_A(0)=8\), \(W_B(0)=2\), and \(W_A+8W_B\equiv24F\pmod 9\) on all inputs. For example, at x=(1,0,0,0) the left side is −12 and the right side is 24, a difference of −36, so this is not an exact rational representation. Here the coefficients would be \(1/24,1/3\), both of valuation −1. This witnesses that the first finite residue relation alone cannot force four terms.

Reproduce with `g++ -std=c++17 -O3 -Wall mod27.cc -o mod27 && ./mod27`; likewise compile and run `crosscheck.cc` to validate the normalized tables against the signed leg products. GCC 14.2.0; [actual cross-check output](metrics.txt).
