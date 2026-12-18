# No odd-characteristic dependence at 10+10 supported masks

We choose the same fixed-support, zero-cross-skew, ordinary-flattening hypotheses as the [9+9 and 9+10 exclusions](NINE_MASK_PAIRED_CENSUS.md). Two exactly ten-mask shores have equal rank in all odd fields. Together with those checks and the [eight-mask theorem](EIGHT_MASK_SHORE_GENERAL.md), a witness needs at least nine masks on each shore and at least eleven on one. No statement here about 9+11 or 10+11.

Use the ten-mask shape banks in the prior report: 400 labeled six-wire and 105 labeled seven-wire supports, after applying the existing five-wire and star theorems. Cyclically rotate the left structural anchor to wire zero: either double-star hub; the pendant hub on the triangle; any K3,3 vertex; either K1,1,4 singleton; either endpoint of the separate edge for the four-path or cancelled four-cycle; and the star hub for seven wires. This leaves 130 left six-wire and 15 left seven-wire labelings. By transposition consider seven-left/six-right for mixed widths. Keep one interleaving under reversal fixing the first wire. Reversal flips a number of pairs equal, modulo two, to the product of the selected nonanchor left bits and all selected right bits; this is even because the right mask is even. Relabeling is already covered by the banks.

The projected binary phase matrix after removing the unit pivot is 9×9. As in the previous census use a Bareiss maximal-rank minor as a determinant certificate. Its odd prime divisors are the only possible rank-loss characteristics. If a candidate minor has an odd factor, explicitly recheck the full rank at each such prime rather than infer a rank drop from that one minor.

| Widths | Interleaving representatives | Comparisons | Full-rank binary blocks |
|--|--:|--:|--:|
| 6,6 | 236 | 12,272,000 | 22,405 |
| 7,6 | 472 | 2,832,000 | 1,685 |
| 7,7 | 868 | 1,367,100 | 3,900 |

The [independent reproduction](ten_ten_census.js) checked all **16,471,100** cases. Chosen maximal-minor magnitudes: 1:6,276,200; 2:6,498,388; 4:2,716,165; 8:518,671; 16:50,528; 24:26; 32:388,752; 64:22,370. The 26 minors of magnitude 24 were all rechecked in GF(3): zero rank losses. No characteristic-two claim, Lean certificate or OpenGoat submission.
