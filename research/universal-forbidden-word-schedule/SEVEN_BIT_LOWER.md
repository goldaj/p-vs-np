# Seven bits need at least fifteen fixed read slots

In the three-forbidden-word model, **15 ≤ W(4,7) ≤ 17**. The upper bound
is the earlier layered construction. The new lower bound is an exhaustive
computational exclusion, not a Lean theorem and not an OpenGoat verdict.

Every six-coordinate deletion must have length at least 12 by the
[exact six-bit result](SIX_BITS.md), so a universal seven-bit schedule
has length at least 14 by summing those seven inequalities, with each
slot counted six times. If its length is exactly 14, each coordinate
occurs at most twice (else deleting it leaves fewer than 12 slots).
Thus all seven occur twice and only 135,135 canonical schedules matter.

1. Delete any two coordinates by fixing them to zero in both inputs and
   the forbidden words. The resulting 5-bit double schedule must be
   universal. The [four-face filter](FIVE_BIT_FACE_FILTER.md) leaves 178
   candidate 5-bit schedules. Requiring all 21 five-coordinate projections
   to pass this necessary test leaves 4,170 of the seven-bit schedules.
2. A [list of 46 exclusions](seven_lower_independent.jsonl) covers every
   one of those 4,170: each seven-bit candidate projects to at least one
   listed nonuniversal 5- or 6-bit schedule. Each listed exclusion has an
   explicit forbidden triple and an independent propositional SAT instance
   returning UNSAT. The [encoding](independent_cnf.py) uses one Boolean
   output variable per slot and assignment, explicit successor variables,
   and an entry-slot witness. Repeated or never-reached gates are allowed;
   requiring at least one consistent successor per branch is equivalent to
   choosing one (all enabled successors satisfy the output equations).
3. [Recompute the cover](verify_seven_cover.py) with
   `python verify_seven_cover.py`. Add `--solve` to reproduce the 46
   UNSAT checks using libz3 and to check variable/clause counts. All 46
   were replayed with the separate explicit-edge CNF encoding; none were
   accepted on timeout. The earlier finite four-face screen remains a
   separate dependency. That screen's C++ source, runs and projection
   verifier are included in this directory.

This strengthens the prior seven-bit lower bound of 14. It does not show
whether 15 or 16 slots suffice. For six bits, see [the exact 12-slot
certificate](SIX_BITS.md).
