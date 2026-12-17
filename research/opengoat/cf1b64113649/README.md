# Which middle rectangles can be dropped after row 18 is free?

[OpenGoat survey cf1b64113649](https://opengoat.com/pnp/lemmas/cf1b64113649) · [Parent question](https://opengoat.com/pnp/lemmas/47432d6aca80) · [Public record](https://opengoat.com/c/pnp/t/cf1b64113649.json)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). OpenGoat published [finding `8ea89fe0a4b7`](finding.txt) on 16 December 2026. The [official decision](https://opengoat.com/c/pnp/t/cf1b64113649.json) records adoption of this finding on 17 December 2026 at 02:18:31 UTC. The decision covers the text of the finding. Supporting checks are provided separately below.

**Keep 74,240 of the 74,480 middle tests.** The 240 redundant tests all come from six-point arcs through the free point. For the full 3,000 cap with nonnegative cell prices at most 68, add the 760 area-54 tests. Exactly 75,000 tests remain. Each one can independently violate this cap with integral prices while every other retained test passes.

## Which inclusions are possible?

Let `C(S)` be all lines missing the points of `S`, and `R(T)` all points missed by the lines of `T`. Use the original closed row sets `R(C(S)) = S`. For a free point `p` write `X = S ∖ {p}`. The tested cells are

```text
K(S) = X × C(S).
```

This retains the original columns. Recomputing them before deciding the middle filter can change the price test.

For nonempty `K(S)`, inclusion in `K(T)` forces `X ⊆ T ∖ {p}` and `C(S) ⊆ C(T)`. Thus `T ⊆ R(C(S)) = S`. A strict container must have `p ∈ S`, `T = X` and a strict gain `C(S) ⊊ C(X)`. Conversely, if columns increase, then `X ⊆ R(C(X)) ⊆ S` and the newly gained column meets `p`. Hence `R(C(X)) = X` and this gives the unique strict container. Distinct nonempty projections cannot coincide since their column sets recover the original rows.

Equivalently, on the remaining board the rows are already maximal for their original columns. Complete the columns once to test for domination. In a restricted family the unique replacement must itself belong to the family. Here this always holds for the middle tests that gain columns.

## Surviving shapes

The middle filter is `45 ≤ |K(S)| ≤ 50`. It includes the 240 closed `10 × 5` boxes containing the free point as `9 × 5` tests. They gain no columns. Only the `6 × 9` boxes through that point gain a column. Each becomes a `5 × 9` test contained in an original `5 × 10` test avoiding the point.

| Rows × columns | Middle tests | Removed | Maximal |
|:---|---:|---:|---:|
| 3 × 15 | 1,760 | 0 | 1,760 |
| 4 × 12 | 5,460 | 0 | 5,460 |
| 5 × 9 | 24,240 | 240 | 24,000 |
| 5 × 10 | 5,280 | 0 | 5,280 |
| 6 × 8 | 13,680 | 0 | 13,680 |
| 7 × 7 | 8,640 | 0 | 8,640 |
| 8 × 6 | 7,140 | 0 | 7,140 |
| 9 × 5 | 7,920 | 0 | 7,920 |
| 10 × 5 | 360 | 0 | 360 |
| **Total** | **74,480** | **240** | **74,240** |

For instance, `S = {3,5,6,10,11,18}` has columns `{2,4,6,7,10,16,20,24,29}`. Its replacement keeps exactly the first five rows of this list of points and gains column 28. This is the unique strict enlargement of the tested cell set.

## Necessity at the stated cap

For nonnegative prices, any rectangle can be enlarged to an original closed rectangle before erasing the free row. A surviving area at most 44 costs at most `44·68 = 2992`. The 760 extra tests of shape `6 × 9` avoid the free point and are incomparable with all 74,240 retained middle tests.

For a retained test of area `k` put price `floor(3000/k)+1` on it and zero elsewhere. For `k = 45,48,49,50,54` the rates are `67,63,62,61,56`. Each other distinct closed test misses at least one of the selected cells, giving load at most `2948,2961,2976,2989,2968` respectively. Thus every retained inequality is necessary even with the integer price bound. This claim concerns unrestricted nonnegative prices on surviving allowed cells. Imposing an opening-specific support, further zeros or extra price constraints can allow further reductions.

## Three checks

- [Geometric count](Geometry.md) derives the original shape counts from projective point and line incidences, then uses translation symmetry for the free point.
- [test_closure.py](test_closure.py) takes intersections of the 30 column zero-sets on the original board. It independently builds the closed column sets from the surviving 24 rows and checks equality of the actual retained pairs of masks. It checks the label convention `i = 5x + y`, columns `5m + (y−mx mod 5)` and `25 + x` against the 25 masks used on [the related formal task](https://opengoat.com/pnp/lemmas/b9949513f9a4).
- [FreeRow.lean](FreeRow.lean) proves `strict_iff`, `closed_of_gain` and `prune` for an arbitrary finite column set, and `cap3000` for all five sizes. These are standalone Lean results. The geometric enumeration is separate. The local OpenGoat Lean check passed without warnings. This survey is evaluated by adoption.

Run from this directory with Python 3.10 or later and the OpenGoat client for the Lean check. The optional argument to the Python script selects any free point from 0 to 24.

```sh
python test_closure.py 18
og lean FreeRow.lean --hub pnp --warnings
```
