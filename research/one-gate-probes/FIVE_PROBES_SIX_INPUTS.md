# Six inputs, five adaptive probes: the exact list size is 11

This finite endpoint does not follow by extrapolating n(n−q)+floor((q−1)²/4), which gives 10 at n=6,q=5. The families and scoring convention are as in [the main report](REPORT.md). No Lean certificate or additional OpenGoat submission is claimed.

**Lower bound.** Take all specified rows of Hamming weight at most two and answer zero to every probe. Each of the 15 functions x_i AND x_j differs from zero on exactly its own pair row in this mask, and the zero constant is different from all of them. At most five of those AND functions can be excluded by five queries, leaving at least 11 distinct specified-output patterns. Their blank fillings are also distinct: the unqueried weight-five rows distinguish every pair of AND supports, and the all-one row distinguishes any AND from zero. Thus no blank filling can serve two of these survivors, even adaptively.

**Upper bound.** [The exhaustive checker](audit_six_five.cpp) constructs the two constants, the coordinates and their negations, and the two binary operations AND and OR for each unordered pair of distinct coordinates: 44 full truth tables. A five-set is good if every answer fibre on the full family has size at most 11. Any specified mask with such a five-set therefore admits the desired strategy. The checker enumerates all masks avoiding good five-sets, using a successor bitmask for each quadruple to enforce this condition as rows are appended. For each remaining mask it merges functions with identical specified outputs. The exact adaptive decision recursion accepts a candidate probe iff both subproblems fit at the remaining depth. The bound nPatterns≤11+remaining is a sound early success because any family of multiple distinct specified patterns has a splitting row. Previously used rows, being constant within the current fibre, cannot falsely act as useful further probes.

Run in this directory:

    g++ -O3 -std=c++20 audit_six_five.cpp -o audit_six_five
    ./audit_six_five

The verified Q=11 result from GNU C++: 7,147,594 good and 476,918 bad fixed five-sets, total C(64,5)=7,624,512. The mask enumeration visited 10,107,312 sets, maximum size 18, and 8,532,418 required the nontrivial adaptive recursion after deduplication. No counterexample was found among the exhaustively covered masks. The same checker with Q=10 fails on exactly the weight-at-most-two mask used for the analytic lower bound.

**Further probes.** Starting with the universal size-11 family of specified representatives, each further informative query removes at least one surviving specified pattern in every answer branch, down to one. The weight-at-most-two lower adversary continues to leave 15−q ANDs plus zero whenever 5≤q≤15. Consequently the entire six-input frontier is closed: for q=0 through 15 it is 44, 32, 24, 19, 14, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, and remains one thereafter, using the earlier q≤4 results.
