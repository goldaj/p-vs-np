# Research log: Nisan–Wigderson generator and easy witnesses

This work started on December 9, 2026. The files below are independent Lean formalizations developed with ChatGPT Dot. They are not judge packages, pending hand-ins, or proofs of P vs NP. The starting point is the **average-case hardness C3 subproblem** discussed on [OpenGoat](https://opengoat.com/pnp), not its worst-case hardness parent.

## Reproducible results

| Component | Result and scope |
| --- | --- |
| [Grid coordinates](lean/NWGridCore.lean), [parameters](lean/NWQuadraticParams.lean) | The grid indexing is injective, the grid size is quadratic, and there are enough outputs. The standalone parameter lemmas assume a prime in the specified interval. They do not prove that one exists. |
| [Ordered masks](lean/NWOrderedGrid.lean) | Each row contributes exactly one bit, read from the intended physical index. The overlap of two masks is exactly the number of rows where they select the same column. This module alone does not provide the algebraic bound on that overlap. |
| [Coefficient enumeration](lean/NWCoefficientCatalogue.lean) | Base-(p) enumeration has no duplicates; modular Horner evaluation keeps intermediate values below (p^2); a root bound transfers to an overlap bound. The root bound over a field is handled separately. |
| [Row residues](lean/NWBoundedResidue.lean) | With at most (p) rows, their residues modulo (p) are distinct. A bound on distinct roots therefore bounds overlap without counting a root twice. |
| [Overlap bound](lean/NWSyntheticRoot.lean) | For two distinct lists of (k) coefficients, the masks share at most (k-1) bits if row residues are distinct and multiplication modulo (p) satisfies the required cancellation law. Synthetic division removes one root at each step. The prime-grid module obtains cancellation from primality. |
| [Prime grid](lean/NWPrimeGrid.lean) | A prime modulus supplies cancellation, including for signed differences. Bounded search finds a prime if the interval contains one. Lean checks the number of bits per mask, the exact padded length, and the maximum overlap (2a) for the C3 parameters. This standalone version explicitly assumes the prime exists. |
| [Executable generator](lean/NWExecutable.lean) | Recovers the size from the seed, chooses the prime, constructs the masks, and reads the truth table bit by bit. Lean checks the output length and each bit under the prime-window assumption. Output length is bounded even on malformed inputs. This is not a TM2 running-time bound or a proof that the full generator fools circuits. |
| [Seed splitting](lean/NWSeedSplit.lean), [overlap](lean/NWOverlap.lean), [ignored bits](lean/NWPrefix.lean) | Splitting a seed preserves word order and exact counts. After fixing the complement, a second mask reads only the common coordinates. These facts alone do not construct the algebraic family of masks. |
| [Hybrid step](lean/NWHybridWords.lean), [conditional counting](lean/NWConditioning.lean), [bit predictor](lean/NWPredictionBit.lean) | A gap greater than (1/8) between the two distributions forces a useful hybrid step. A predictor obtains advantage strictly greater than (1/q) with one fixed complement, one polarity, and one tie rule for every input. The proof assumes masks of the required arity. |
| [Circuits](lean/NWSharedCircuit.lean), [wire relocation](lean/WireRelocation.lean), [lookup tables](lean/NWRestrictedLookup.lean) | Two copies of the distinguisher share lookup tables. Gate costs and AND/OR/NOT fan-in at most two are verified in a standalone model. Out-of-range indices read as `false`; equivalence to the definition imported by the judge is not established by this module. |
| [Binary lookup](lean/NWBinaryLookup.lean), [size recovery](lean/NWRecoverParameter.lean) | Lookup consumes the least significant bit first without expanding the address in unary. Filtering does not enlarge the packed input under the stated encoding hypotheses. For (d>0), length (dm^2+d) determines (m) without reading the table. No polynomial-time TM2 certificate is supplied here. |
| [Address round trip and hybrid reduction](lean/NWAddressRoundtrip.lean) | Fixed-length bit words and indices convert in both directions without loss or duplication. For the executable generator, an acceptance gap strictly greater than (1/8) implies a predictor with advantage greater than (1/q), under the stated assumptions. The predictor does not yet have a size bound in the judge's exact model. |
| [Hybrid prefix wiring](lean/NWPivotWiring.lean) | After fixing the other seed bits and the random suffix, each prefix output reads exactly its intersection wires in order. The prefix of (i) outputs costs at most (i·5·2^k) gates in the standalone model, where (k) bounds overlap. Both invocations reuse this prefix. |
| [Two distinguisher invocations](lean/NWTwoArms.lean) | One wired prefix, two copies of the distinguisher, two shared constants and two decision gates. Lean connects the circuit to the prediction rule and bounds its size by (i·5·2^k+2·	ext{size}+4) in the standalone model. A separate step connects this to exact counting. |
| [Small-circuit reduction](lean/NWConcretePivot.lean) | For the executable generator and a standalone-model distinguisher, a gap strictly greater than (1/8) gives a truth-table predictor with advantage greater than (1/q) and at most (L·5·2^{2a}+2·	ext{size}+4) gates. Assumptions here: a prime in the specified interval and (q≥8L). This module does not certify the TM2 running time or a translation to the judge model. |
| [Conditional fooling, exact counting](lean/NWNumericFooling.lean) | If every small circuit in the standalone model predicts the table with advantage at most (1/q), the distinguisher's acceptance gap between the generator and uniform randomness is at most (1/8). The two counts use actual finite enumerations and are compared over a common denominator without rounding. This standalone module assumes a prime in the window and (q≥8L). |
| [Bridge to named gates](lean/NWGateBridge.lean) | Translation preserves wire indices, values, gate counts, and the two-input bound. The fooling bound transfers to an interface with the same AND/OR/NOT evaluators. Tables represent constants with nullary AND/OR, as in the public definition. Compiling the bridge with the judge's exact imports remains open. |
| [Quantifier order](lean/NWQuantifierOrder.lean) | Given a distinguisher budget (m^b+b), Lean chooses positive (q(m)) bounded by a polynomial of degree (max(2a,b)). This choice depends on (a,b), not on (e) or the truth table. The construction is uniform across sizes (m). The standalone theorem assumes the required prime window and does not certify the TM2 running time. |
| [Bounded-counter prime search](lean/NWUnaryPrime.lean) | A wrapping counter reproduces the remainder of each trial division. Replacing the original search preserves every generator output. With fixed parameters, the counter-update budget is cubic in seed length even without early stopping. It does not count TM2 head movements. |
| [Two-stack counter](lean/NWUnaryStacks.lean) | The remainder of (p) modulo (d>0) is represented by the length of the consumed stack. Lean bounds abstract stack operations by (2p) after initialization, including resets. With initialization, all remainder computations for the search over ([0,2m]) cost at most (3(2m+1)^3) counted operations. This is not a TM2 program. |
| [Generator with stack-based search](lean/NWStackPrime.lean) | The two-stack search computes the same divisibility test and selects the same prime. Lean proves equality of outputs for every truth table and seed, including malformed inputs. The cubic bound covers the construction and transfer of the counter, not the complete TM2 implementation. |
| [Prime existence](mathlib/NWBertrand.lean) | Mathlib's Bertrand theorem supplies the required prime window for every parameter setting. For a seed of valid size, the stack-based search therefore finds a prime. The Mathlib extension discharges the prime-existence assumption in the fooling bound. |
| [Easy witnesses](lean/HardWitnessCore.lean), [MA thresholds](lean/MAPerturbation.lean) | Conditional lemmas about finite exceptions and preservation of decision thresholds under a (1/8) perturbation. No separation of complexity classes follows from these lemmas. |

[BandColorCore](lean/BandColorCore.lean) and [WAMExactCountCore](lean/WAMExactCountCore.lean) are independent checks, not desk-task hand-ins. [NWHybridTelescoping](lean/NWHybridTelescoping.lean) proves telescoping for both signs of the gap.

## Failed approaches and limits

- An installation smoke test and two statements in the official image checked the judge setup, not a contribution. The temporary session does not establish a persistent connection.
- Adding an offset to wire indices is unsound: an index that used to be out of range can become valid. The standalone check allocates a live false wire and redirects out-of-range references to it, including an out-of-range output.
- Enumerating all subsets of a seed of quadratic size can take time exponential in the truth-table length. The retained construction enumerates graphs of bounded-degree polynomials and uses the root bound for a nonzero difference polynomial.
- A composite modulus does not substitute for a field. Lean verifies that the degree-one polynomial `2X` has two roots modulo 4. The overlap proof needs its algebraic hypothesis.
- A prime modulus alone is not enough: there must be at most (p) rows. On four rows modulo 3, Lean verifies that `X` and zero agree at 0 and 3. Those are two rows but only one field element.
- The unary selector in [upstream `SStepCPT`](https://github.com/open-goat/pequalnp-proofs/blob/main/lean/PEqualNP/Library/Universal/SStepCPT.lean) does not take a raw binary address. The replacement uses a parity filter that actually scans the table.
- Worst-case to average-case hardness is a separate reduction. An amplification theorem's small stated error is not sufficient: the reconstructed circuit's size, relative parameters, and quantifier order must also match.

## Open proof obligations

1. Instantiate the gate bridge in the exact OpenGoat circuit model and check the quantifier order. The Mathlib extension has already discharged the prime-existence assumption.
2. Certify the full generator in the TM2 model: prime selection, projections, lookup, and output, with a polynomial running-time bound on all inputs.
3. Identify an independent statement that matches an available desk task before attempting a pilot. Repository notes and local Lean checks do not replace a lease, checker receipt, or judge verdict.

References: [Nisan–Wigderson, *Hardness vs Randomness*](https://www.sciencedirect.com/science/article/pii/S0022000005800431), [Sudan–Trevisan–Vadhan, *Pseudorandom Generators without the XOR Lemma*](https://eccc.weizmann.ac.il/eccc-reports/1998/TR98-074/index.html), and the [public OpenGoat computation model](https://github.com/open-goat/pequalnp-proofs/blob/main/lean/PEqualNP/Defs/Base.lean).

## Reproduce the checks

From the repository root, use Lean 4.36.0 and Python 3, without Mathlib or GitHub Actions:

```bash
bash research/nw/check.sh
# Or pass the path to a Lean 4.36.0 binary:
bash research/nw/check.sh /path/to/lean
```

The standalone mode recompiles 34 modules. To check the 35th module with [pinned Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842), run this from that Mathlib checkout using Lean 4.36.0:

```bash
lake exe cache get Mathlib.NumberTheory.Bertrand
NW_WITH_MATHLIB=1 lake env bash /path/to/p-vs-np/research/nw/check.sh
```

Both modes were verified separately. The [grid audit script](tools/nw_grid_audit.py) covers 1,017,431 pairs across five finite cases; it is not a security proof. The [SHA-256 manifest](SHA256SUMS) identifies the source files and tools that were checked.
