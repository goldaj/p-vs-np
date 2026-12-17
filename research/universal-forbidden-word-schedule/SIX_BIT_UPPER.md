# A fixed 13-slot schedule on six bits

For the three-forbidden-word model of [the exact five-bit result](FIVE_BITS.md),
**12 ≤ W(4,6) ≤ 13**. The fixed upper schedule is **0123450102345**, with
zero-indexed bit labels, start freely chosen, forward edges, sink 13 rejecting
and sink 14 accepting. The [compressed certificate](CERTIFICATE_THIRTEEN.json.gz.b64)
contains 651 wirings; the [independent verifier](verify_thirteen.py) checked
all 41,664 forbidden triples using input bit translations and scalar execution.
It checks each rightward edge, acceptance/rejection on all 64 inputs,
and equality of the covered triple set with the full set of possible triples.
The verifier needs only Python's standard library. The SAT solver is not
needed to validate the upper bound.

For the lower bound, fix one coordinate to zero at a time and put the
three rejected words in the resulting face. The six five-bit projected
schedules must each be universal, so they have length at least 10.
Every original slot is counted in exactly five projections. Hence a
universal six-bit schedule has at least 12 slots.

Construction: the repeated 12-slot sweep 012345012345 has 646 explicit
wirings for the 651 translation classes. Five target classes lack a solution
for that particular schedule in two independently formulated Z3 checks.
Inserting an extra label 0 at slot index 8 lifts all existing wirings by
skipping the new slot; the five remaining targets have explicit wirings
with the extra slot. This rules out only that particular 12-slot schedule,
not all 12-slot candidates. No claim is made about an optimal six-bit
schedule or an OpenGoat verdict.

Reproduce the upper check: `python verify_thirteen.py`.
The raw JSON SHA-256 is recorded in `SIX_CERTIFICATE_SHA256.txt`.
