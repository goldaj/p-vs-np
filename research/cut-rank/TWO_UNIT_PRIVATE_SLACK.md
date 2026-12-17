# Two units of slack above the private-singleton count

In a connected leaf-free subcubic C4-free matrix other than the Fano block, choose a row basis of rank r with weight B. Let p be its number of private/singleton columns (one per private-bearing row), q=r−p, e its number of private–private pair labels, and δb the number of degree-two full columns. If q≥4, then

```
p ≤ 3r+B−E−2.
```

This uses the prior [high-link and good-row lemmas](https://github.com/goldaj/p-vs-np/commit/44adb0bef18925c4a7b91af7bb4b18e8e021d0cf) and [Fano isolation argument](RANK_NINE_DIMENSIONS.md). A high column is a two-incidence basis label of full degree three. A saturated nonprivate row has three high links to private rows. If none of these private neighbors has two highs, the block is isolated Fano. A good private row has two highs and a full degree-three singleton; it cannot link two saturated rows.

Write a for the number of pair labels. Then e≤δb since private–private pairs cannot be high. The quantity L=3q−(a−e) counts nonprivate–nonprivate pair labels, all nonprivate incidences in heavy labels, and basis row deficiencies on nonprivate rows. In particular L≥0, and a=3b−B−2p for b full columns gives 3r+B−E−p=(δb−e)+L. We exclude slack zero and one.

- At zero all nonprivate rows are saturated and all private singletons cubic. A double-high neighbor would be good and link two saturated rows, impossible; hence isolated Fano.
- If δb−e=1 and L=0, every nominal q slot is a private pair. If the remaining deficient column is a singleton, it is the only possible bad double-high private row and affects at most two saturated rows. Otherwise it is a private–nonprivate pair, so only its q endpoint loses a high and can provide at most two good links to the q−1 saturated rows. In either case q≥4 leaves a saturated vertex with only one-high neighbors.
- If δb−e=0 and L=1, all remaining pairs are high and all singleton columns cubic. One heavy incidence or one basis deficiency again leaves a lone unsaturated q with just two highs, too few for the others. If instead L counts one q–q high, its third row selects one endpoint U and both private neighbors of U (to cancel their highs), using all its entries. Neither can attach another high: at the opposite endpoint V it cannot cancel since V is unselected; at any saturated vertex it would need all three singleton neighbors selected. A good neighbor of a saturated q therefore attaches to V. In the third row of the corresponding high at V, choosing V forces its other neighbor's singleton and choosing U cancels the q–q high; the two one-high neighbors of U each contribute an additional entry, making at least four. Contradiction.

Whenever degree-two row supports are disjoint, take all of them in the basis. On shores a,b this yields B=3r−3a+E and p≥2b−B, hence 6a+2b+2≤9r+E whenever q≥4. This conclusion is for this fixed-matrix class and has not been formalized in Lean or submitted to OpenGoat.
