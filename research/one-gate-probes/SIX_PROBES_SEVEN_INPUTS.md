# Seven inputs, six probes: the exact adaptive list size is 16

The mask of all rows of weight at most two gives the lower bound. On a transcript of all zeros, each probe excludes at most one AND x_i AND x_j. Fifteen ANDs and the zero constant survive six probes out of the original 21 ANDs. All these truth tables still have distinct specified patterns and distinct blank fillings (co-singletons distinguish the pair supports, and all-one separates the ANDs from zero).

The [C++ checker](audit_seven_six.cpp) proves the upper bound. First test five-sets at the relaxed threshold 17. If a specified mask contains a five-set with every full-function fibre of size at most 17, query it, and invoke one adaptive distinguishing query only if 17 distinct specified patterns survive. That extra query leaves at most 16. The mask enumeration covers the complement of this sufficient condition. For each of its nodes the gate family is partitioned incrementally by specified output, splitting every class by the next row. After picking one representative per class, the adaptive recursion tries all informative rows and requires both answer branches to pass with one less query. The count shortcut is valid because each informative query decreases the number of specified patterns by at least one regardless of answer.

    g++ -O3 -std=c++20 audit_seven_six.cpp -o audit_seven_six
    ./audit_seven_six

Verified exit zero: 260,088,024 good and 4,478,376 bad fixed five-sets for cutoff 17. The complement search visited 523,362,912 masks, largest size 24, and checked 460,670,152 of them using the nontrivial adaptive recursion. No omitted mask lacked a good five-set. The computation is exact, but is not a Lean theorem and was not a new OpenGoat submission.

## Full seven-input frontier

The earlier theorems and [five-probe certificate](FIVE_PROBES_SEVEN_INPUTS.md) give the first six values for q=0 through q=5: 58, 44, 35, 29, 23, 18. The first value follows from 7²+7+2, and the next values from the respective one-through-five-probe results. For 6≤q≤21 the exact value is 22−q: the all-zero weight-at-most-two mask supplies the lower bound, and the size-16 list from six queries shrinks by at least one with each additional informative probe. Thereafter one representative suffices.
