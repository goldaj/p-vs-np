# A clause- and degree-optimal exact-width-four unique pin on ten variables

Modify the [nine-variable witness](WIDTH4_N9_CAP9.md) by removing `[384,17]` and `[256,112]`, then adding `[256,529]`, `[896,16]`, and `[512,224]`. The same bit-mask convention applies, with 512 as the bit of the tenth variable. This is a two-clause replacement that adds one net clause.

Run `node research/exact-three-pin/verify_cap_n10.mjs`. The self-contained checker verifies 21 distinct exact-width-four clauses on ten variables and enumerates all 1,024 assignments; only zero is satisfying. The degrees are nine on each original variable and three on the new variable.

The clause count is optimal by the existing [Jamison bound](JAMISON_EXACT_WIDTH_OPTIMUM.md): `16+10-4-1=21`. The maximum degree is optimal among 21-clause families by `ceil(4*21/10)=9`. A rewrite removing only one old clause and adding two cannot reach cap nine: the new variable would occur at most twice, leaving at least 82 incidences for the nine old variables, whose degree-nine capacity is 81. Thus two removals are also minimal in this restricted extension model.

This is a finite independently checked construction, not a Lean theorem, an OpenGoat submission, or an asymptotic complexity result.
