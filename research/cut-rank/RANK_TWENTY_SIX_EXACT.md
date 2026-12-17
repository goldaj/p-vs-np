# Rank 26: exactly 135 ones

The rank-22 witness (114 ones) and a disjoint rank-four Fano block (21) attain **135** in the C4-free subcubic binary-matrix class.

The [universal inequality](GENERAL_CROSSING_BOUND_1017_193.md) initially permits E≤137. Suppose E=136 or 137 at rank 26. Deleting a leaf and its neighbor loses at most three ones and at least one rank, contradicting [the rank-25 maximum 129](QUANTITATIVE_PRIVATE_SLACK.md). Two overlapping degree-two supports on either shore could be eliminated by deleting their three columns, removing at most nine ones and dropping rank by at least two; that contradicts [the rank-24 maximum 126](RANK_TWENTY_THREE_AND_FOUR.md). Both shores A,B have size at least 46. In a connected graph, [quantitative private slack](QUANTITATIVE_PRIVATE_SLACK.md) gives 30A+2B≤51·26+E≤1463, but 32·46=1472. Disconnected partitions attain at most 135 by the same recurrence used for rank 22, with known bounds updated through rank 25. Thus 135 is exact.

## Shape of a connected maximizer

First, every maximizer at rank 24 is cubic after zero rows/columns are discarded. Indeed each connected component must achieve the ratio 21/4: the upper table through rank 23 has no ratio exceeding it, so equality components have ranks 4k. For a connected maximizer of rank 4k≤48, deleting a leaf would leave at least 21k−3 ones at rank at most 4k−1, while the general bound permits at most 21k−5. Two overlapping degree-two supports would leave at least 21k−9 at rank at most 4k−2, whose bound permits at most 21k−10. For non-Fano components the quantitative dimension bound now reads 30A+2B≤225k, with A,B≥7k. A shore of size 7k+1 would already cost 224k+30>225k for k≤12. Both shores have exactly 7k vertices, hence the matrix is cubic; the Fano component is already cubic.

At rank 26 with E135, overlapping degree-two supports would force all nine deleted incidences and leave a cubic rank-24 extremizer. Every row that met those deleted columns must disappear, as a surviving row could not still be cubic. The removed part is therefore a separate block of nine ones and rank two, contradicting the rank-two maximum six. Leaf deletion is still impossible. Consequently in the connected case quantitative slack rules out any shore of size 46 or larger (the other has at least 45), leaving a cubic 45×45 graph. This is a necessary shape, not a connected witness.

For reference, the dimension inequality also extends to overlaps in a leaf-free graph: if k is the cycle rank of the simple graph whose edges are the degree-two row supports on shore A (as pairs of column vertices), choose a spanning forest basis for these rows, then extend it with cubic rows. Its weight is 3r−3A+E+k, giving 30A+2B≤51r+E+10k in the same connected non-Fano setting.

This is written fixed-matrix mathematics, not an OpenGoat submission or a separation of complexity classes.
