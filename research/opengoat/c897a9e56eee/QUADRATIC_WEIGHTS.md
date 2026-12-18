# Exhaustive six-variable quadratic weight audit

The [all-even residue branch](ALL_EVEN.md) uses two facts: a nonzero six-variable quadratic Boolean polynomial has weight 16 or at least 24, and every weight-16 support is an affine four-flat. This is a finite audit of exactly those facts, independent of the other residue hypotheses.

For each of 32,768 squarefree quadratic parts, apply the integer Walsh transform to its sign table on 64 points. For a linear mask the corresponding Walsh entry is `64-2*weight`; adding the constant flips its sign. This counts all 4,194,304 tables, without materializing a matrix of their evaluations. Pointwise reevaluation of every weight-16 word checks cardinality and XOR closure of its translated support. There are exactly 2,604 distinct accepted supports, the expected `4 * [6 choose 2]_2`.

Run `node quadratic_weight_audit.js`; exact result `{"hist":{"0":1,"16":2604,"24":291648,"28":888832,"32":1828134,"36":888832,"40":291648,"48":2604,"64":1},"min":2604,"distinct":2604}`. The histogram and support certification are exhaustive computations in this six-variable Boolean domain, not a Lean theorem and not a proof of the OpenGoat task.
