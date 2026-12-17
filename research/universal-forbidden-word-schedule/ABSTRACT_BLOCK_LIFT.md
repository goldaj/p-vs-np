# A finite test for extending the seven-bit optimum

The exact seven-bit sequence is 012345630421564. Its label 4 occurs
three times; the other six labels occur twice each. A way to generalize
the sequence is to replace each occurrence of label 4 by a consecutive
scan of the same block of m coordinates. This has length 12+3m for
k=6+m, exactly the current lower bound 3k−6. Merely knowing that the
seven-bit sequence is universal does **not** justify this lift.

## Sufficient finite property

On the six non-expanded coordinates retain six Boolean input variables.
Replace the expanded coordinate by one abstract input taking up to four
values: the at most three distinct block strings seen among the rejected
words, plus OTHER. At each of the three special slots, permit a test
of equality to one named value, independently chosen for that slot.
At ordinary slots query their usual individual bits. Keep forward edges
and two sinks as before. If some wiring in this model rejects precisely the
three forbidden abstract rows for every allowable target, the same fixed
sequence is universal after block expansion: implement a chosen abstract
test by comparing the block bits in sequence to that named string,
jumping to the 'not equal' successor at the first mismatch. This uses
exactly m physical slots for each comparison. OTHER never equals any
named string, and the abstraction covers every original input.

If all three rejected words have the same block value, delete the
special slots and use 12-slot six-bit universality. Redirect its reject
arcs to the last block scan and reject only on equality to the shared
value. For two named block values, translation of the six Boolean
coordinates can set the singleton category's word to zero. The
two forbidden words at the other category are any unordered distinct
pair: 2,016 cases. With three named block values, use a multiset of
three Boolean words modulo translations and permutation of named
categories, allowing repeated words at different categories. These are
finitely many fixed-dimensional cases, independent of future k.

## Pilot and caveat

The [CNF pilot](abstract_block.py) gives each special slot a selector
for the tested equality, and each edge a global selector shared
across all input rows. In 23 deliberately selected cases, 10 of 11
two-category instances and 4 of 12 three-category instances were
satisfiable; the remaining nine timed out. No opposite conclusion
follows from these timeouts. The check is weaker in scope than a
complete enumeration and no universal lift follows. A counterexample
to this restricted model also would not imply a counterexample to
the entire original fixed-schedule problem. See the [pilot log](ABSTRACT_BLOCK_PILOT.txt).

A separate direct eight-bit attempt has found a substantial subset of
explicit wirings behind the length-18 candidate 012345637042157647,
but it is not universal-certified. The present established general
interval still has three possibilities: 3k−6 through 3k−4.
