# Reversed four-blocks: an exact nonadditivity family

Let R_m be the concatenation of m decreasing blocks of four consecutive values, with the blocks in increasing order. The shortest adjacent-block-transposition distance to sorted order is **2m for even m**. This follows from the [odd-cycle bound](REPORT.md) and a four-move pair construction, not from a Lean or OpenGoat verdict.

Write π for the seam permutation on 0,…,4m, including the usual boundary label. A single block offset by a contributes the five-cycle (a,a+3,a+1,a+4,a+2). Appending a block left-composes this shifted cycle with the current seam permutation: the seam-successor rule changes the old edge entering the shared boundary a to the new first successor of a, leaving the other old outgoing edges unchanged. The two cycles share exactly a, hence splice into one. This proves by induction that R_m has one odd cycle of length 4m+1. The odd-cycle bound is then 2m. Directly compared the composition with the successor rule for m=1 through 50, exactly.

Two blocks admit the path

`43218765 → 43276518 → 43651278 → 45123678 → 12345678`.

Each arrow exchanges adjacent nonempty blocks. Applying this independently to each pair gives 2m moves for even m. The single block 4321 requires three moves: none of its ten moves decreases the initial odd-cycle bound of two, and three swaps suffice. Thus odd m lies between 2m and 2m+1. For m=3 an exact search visited all 138 distinct states reachable along odd-bound-decreasing paths without reaching identity; a six-move sort would have to decrease the bound every time. Seven moves suffice by the pair and singleton constructions. The general odd-m case is not settled here.

This shows why summing separate reversal-pattern bounds is unsound: blocks each have distance three in isolation, but a pair has distance four rather than six. No claim concerns arbitrary block families or the complexity of finding optimal transpositions.
