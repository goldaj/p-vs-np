# Exact seven-bit fixed schedule: fifteen slots

**Result: W(4,7)=15** in the fixed-order three-forbidden-word model. A matching
schedule is **012345630421564** (coordinate 0 is the least significant bit).
Start anywhere in the 15 slots; forward-only successors, sink 15 rejects,
sink 16 accepts. The [lower-bound census](SEVEN_BIT_LOWER.md) independently
excludes 14 slots. This closes the earlier interval [15,17] on seven bits.

The certificate is split across the `SEVEN_WITNESS.part*.b64` files purely
to keep the transport compact. The [standard-library-only verifier](verify_seven_witness.py)
reassembles and hashes the exact JSON, checks forward edges, executes all 128
inputs on each of 2,667 representative wirings, and checks that translations
of their rejected sets cover each of the 341,376 triples.
For any translation u, swap the true and false successors at every slot
whose label has bit 1 in u. That rewiring evaluates the original graph on
x XOR u, so the declared coverage has constructive witnesses without
trusting the search solver. Reproduce: `python verify_seven_witness.py`.

Search provenance: 651 common-bit representative wirings were lifted from
the [six-bit optimum](SIX_BITS.md), by adding a final check on the new
coordinate and bypassing its earlier slots. The remaining witnesses came
from explicit-edge CNF and a separate truth-table bit-vector encoding,
sometimes with restricted edge choices as a heuristic. The standalone
verifier checks the actual wirings, not the solver's claims or its
restrictions. No timeout or unsatisfiability report is used for this upper
bound. The lower bound is separately computational, not Lean.

For k>7, the current general interval remains
[3k−6,3k−4](GENERAL_LOWER_FROM_SEVEN.md). A universal lift preserving this
15-slot optimality has not been established. Repository result, not a new
OpenGoat decision or an unrestricted P vs NP result.
