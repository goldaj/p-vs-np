# Finite width-four pin certificates checked in Lean

[WidthFourPins.lean](WidthFourPins.lean) certifies three explicit families by ordinary `decide` (not `native_decide`). Each certificate checks the exact clause count, distinctness, width four, the degree vector and that the only satisfying assignment is zero among all words on the stated variables.

| Variables | Clauses | Maximum degree of certificate | Minimum possible cap among clause-minimal families |
|---:|---:|---:|---|
| 9 | 20 | 9 | 9 |
| 10 | 21 | 9 | 9 |
| 11 | 22 | 10 | Between 8 and 10; exact value not resolved |

For 11 variables append the falsifying cube `[1024,515]` to the [ten-variable witness](WIDTH4_N10_CAP9.md). The first 21 clauses already force all ten old bits to zero; then this last cube excludes the word with just the new bit on. The occurrence bounds in the last column use the paper's [clause lower bound](JAMISON_EXACT_WIDTH_OPTIMUM.md) and a separate incidence count; these general lower-bound arguments are not part of this Lean file.

The file compiled offline in the pinned judge library via `og lean`, image digest `sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`. This was a task-free compilation, not a reservation, receipt for a task, or OpenGoat platform verdict.
