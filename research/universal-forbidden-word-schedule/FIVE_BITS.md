# Exact five-bit universal schedule: ten slots

**Result: W(4,5)=10** in the fixed-label, forward-edge model for rejecting
exactly three forbidden five-bit words. One schedule is **0123042134**,
using zero-indexed coordinates and allowing entry at a chosen slot.
This improves the previous 11-slot construction on five bits, not a result
about unrestricted circuits or P vs NP itself.

**Lower bound.** Delete each coordinate in turn by fixing it to zero.
A universal five-bit schedule induces a universal four-bit schedule in each
face. Each must have length at least 8 by the [exact four-bit calculation](FOUR_BITS.md).
Every original slot appears in exactly four deletion projections, so four
times its length is at least 5·8, giving at least 10 slots.

**Upper bound.** The [certificate](FIVE_BIT_CERTIFICATE.json) supplies one
entry slot and the two outgoing edges of each of the ten slots for each of
155 translation representatives of forbidden triples. Sink 10 rejects and
sink 11 accepts. Bit coordinate 0 is the least significant bit. For an input
translation, swap the two arcs at each slot whose label is a translated bit.
The schedule does not change.

The standard-library-only verification mode in [certificate.py](certificate.py)
checks rightward edges, simulates all 32 input words for each certificate
and each translation, compares exact rejected sets, and checks that the
covered triples are exactly the 4,960 distinct triples. This was run
successfully (158,720 scalar evaluations). The construction was generated
with a bit-vector SAT model; SAT solving is not part of certificate
verification and no unsatisfiability claim from that model is needed for
the upper bound. [Face filtering](FIVE_BIT_FACE_FILTER.md) is a reproducible
search accelerator, not necessary to check this specific upper witness.

Run from this directory: `python certificate.py`. Optional regeneration:
`python certificate.py generate` using libz3 and [target_sat.py](target_sat.py).
Repository result, not a new OpenGoat submission or verdict.

**Lean cross-check.** [FiveBits.lean](FiveBits.lean) checks each of the 155 representative rows separately by kernel reduction with `decide`, including forward-edge admissibility and all 32 input evaluations. It compiled in the pinned OpenGoat Lean image offline (exit 0; dependency audit on the first and last row reports only `propext`). Translation coverage remains checked by the independent Python verifier. The lower-bound search is not formalized here. This is not a judge receipt.
