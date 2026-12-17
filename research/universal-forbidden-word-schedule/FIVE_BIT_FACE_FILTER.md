# Five bits: 178 ten-slot schedules survive necessary four-face tests

The target class is the Boolean function which rejects exactly three distinct
words. Slot count uses the same fixed read schedule, arbitrary forward edges
and free terminal decisions as FOUR_BITS.md. Previously, the four-coordinate
restriction proved that 10 slots, if universal at five bits, must query each
label exactly twice: a single-use label would force at least 11 total slots.
There are 945 canonical five-label pair schedules.

For each coordinate, place the rejected triple in the face fixing that
coordinate. Evaluation on the face fixes every branch on the deleted label;
bypass its two slots and keep the order of the other queries. A universal
five-bit schedule therefore has five universal four-bit deletion projections.
When the first two labels of a projected schedule are equal, its first node
can absorb its same-label successor for each branch. The second slot is then
redundant: no prior slot except the first could reach it. This would give at
most seven slots, already known insufficient. That leaves 630 five-bit
schedules and 90 distinct four-bit projections to test.

Each four-bit test is exhaustive: process slots backward, enumerating all
possible pairs of branch functions from the already-wired
suffix (including constants). Equal cofactors for a branch are interchangeable
when constructing its parent's truth function. Slots realizing duplicate
functions can be skipped, as the same function is already reachable later.
Record every output encountered, since the graph may start at any slot.
Complementing the input coordinates swaps branch edges within slots without
changing the schedule. Thus the 560 triples reduce to 35 translation orbits
of size 16 (an odd-cardinality set has no nontrivial translation stabilizer).
Counting either rejection masks or complementary acceptance masks gives the
same result by swapping terminal labels.

The recorded runs check all 90 projections; 41 cover all 35 target orbits.
Of all 945 five-bit schedules, **178** pass every necessary face test. The
enumerator visited **1,745,828,080** reverse states. The list is not a set of
verified five-bit universal schedules. The exact five-bit slot count remains
either 10 or 11; this does not close the gap.

Reproduce with g++ -O3 -std=c++20 double_shard.cpp -o double_shard. Run
double_shard BEGIN END on disjoint zero-indexed half-open chunks of [0,105),
save stdout as shard-result/BEGIN, then run python closure.py shard-result.
The checked per-schedule stdout is included below the derived candidate list
in the result artifact.
