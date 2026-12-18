# No odd-characteristic dependence at 9+11 supported masks

Same assumptions as the [9+9/9+10 result](NINE_MASK_PAIRED_CENSUS.md): fixed local supports, zero cross-shore skew, normalized ordinary flattening. Exact 9+11 support sizes are invariant in odd characteristic. Together with [10+10](TEN_MASK_PAIRED_CENSUS.md) and the [eight-mask theorem](EIGHT_MASK_SHORE_GENERAL.md), any witness needs at least **21 masks in total**; with exactly nine on one shore it needs at least twelve on the other. The 10+11 and 9+12 cases are not decided here.

## Eleven-mask shape bank

The count 11 is prime, so only one nontrivial connected edge component is possible. There are at most ten supported edges. Ten edges means every higher mask vanishes, hence the graph is complete multipartite by the rank-two argument: the possibilities are K5, K2,5 and the ten-leaf star. Nine edges leaves only one higher mask, necessarily a four-mask by the rank-two implication; the unique-four-mask pivot confines all active wires to this nonsingular block, which cannot have the required eleven masks.

For at most eight edges, treat connected small graphs by recursively counting graph-perfect matchings of every principal even mask: count zero forces absence, count one forces presence, and multiple matchings leave an optional mask. Keep all choices reaching eleven, even if they do not occur for actual coefficients. No nonstar tree with at least eight active vertices can survive: a tree with m edges and maximum degree below m has at least m−2 disjoint edge pairs, each forcing a distinct four-mask. At eight vertices and eight edges the graph is unicyclic. A cycle of length eight alone forces more than two four-masks. If an edge lies wholly off the cycle, pairing it with each cycle edge gives distinct forced four-masks (at most one of its endpoints is adjacent to the cycle). Otherwise all off-cycle vertices are leaves; each pairs with cycle edges avoiding its attachment, giving at least three forced masks overall. Thus no such nonstar survives, and all true stars were handled already.

The only extra exclusion inside the small-graph generator is the six-wire K2,4 with eight edges, where precisely two nonzero four-masks would be needed. Its four-mask values are 2×2 minors of an all-nonzero 2×4 block. Such minors are nonzero exactly between different column-ratio classes. There are either none or at least three. The ten-edge K5 and K2,5 have no higher masks and are included explicitly.

## Independent census

Generate right banks of 493, 660, and 231 supported-mask lists at five, six, and seven active wires, respectively. Their counts by edge number are (5:12, 6:120, 7:180, 8:180, 10:1), (5:360, 6:180, 7:120), and (6:210, 10:21). Anchor the nine-mask shore as in the paired-nine report (55 six-wire labels). Retain interleaving representatives after left anchor rotation and reflection, then check the 8×10 normalized binary phase block by the same fraction-free maximal-minor rule.

[Independent reproduction](nine_eleven_census.js) exactly matched the earlier checksum on **17,014,470** cases. Interleaving representatives by right size: 126,236,396. Chosen maximal-minor magnitudes: 1:6,704,228; 2:6,434,416; 4:3,212,524; 8:571,929; 16:91,373. Every certificate is a power of two, so no odd-prime fallback is required. No Lean certificate or OpenGoat submission.
