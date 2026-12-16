# An independent count in the projective plane

This derivation uses no search. It counts every closed rectangle with at least 45 cells **before** the free row is removed. The [deletion argument](README.md) then gives the surviving tests.

## How many lines can miss a point set?

Complete the given affine plane to the projective plane over the five-element field by adjoining the six directions and their common line at infinity. Each of the 31 lines has six points. Each point lies on six lines. Two points have one common line and two lines have one common point. These statements also hold after interchanging points and lines.

For an `s`-point set, let `k(L)` be its intersection size with line `L`. Write

```text
Δ = sum over k(L) ≥ 3 of (k(L)−1)(k(L)−2)/2
m = 31 − 6s + binom(s,2) − Δ
```

Then `m` counts the lines disjoint from the set. This follows by summing `1 − k + binom(k,2)` and subtracting the terms with `k ≥ 3`. An arc has no three collinear points, so `Δ = 0`.

Two small bounds sharpen this formula.

- **Seven points give m ≤ 8.** If `Δ ≤ 1` there are no lines meeting the set in four or more points. With no triple there are zero tangents. With one triple there are three tangents, by counting pairs and incidences. At each external point the six lines through it count the seven chosen points once each. At least one of the six lines must meet the set an odd number of times. Even three tangents and one triple can cover at most `3·5 + 3 = 18` of the 24 external points. Thus `Δ ≥ 2`.
- **Eight points give m ≤ 7.** Each chosen point lies on some line meeting the set in at least three points, since the seven others occupy at most six directions. If `Δ ≤ 3`, a four-point line would exhaust this budget and leave the other four points uncovered. The only remaining possibility is exactly three triples. The 28 pairs account for 19 ordinary two-point lines, leaving exactly one tangent from the 48 incidences. Each of the five external points on this tangent must lie on another odd line, since the six lines through it count eight points. Three triple lines cannot meet the tangent in five places. Thus `Δ ≥ 4`.

## Count the point sets at the upper end

The following table gives all the types needed. The last column counts labelled point subsets, with the plane fixed.

| Points | Δ | Disjoint lines m | Sets |
|---:|---:|---:|---:|
| 3 | 0 | 16 | 3,875 |
| 4 | 0 | 13 | 15,500 |
| 5 | 0 | 11 | 18,600 |
| 5 | 1 | 10 | 93,000 |
| 6 | 0 | 10 | 3,100 |
| 6 | 1 | 9 | 62,000 |
| 7 | 2 | 8 | 46,500 |

**Arcs.** There are `31·30·25/6` triangles. To extend a triangle, four-arc or five-arc, avoid the lines through pairs. Their unions have 15, 25 and 30 points respectively. Indeed for an arc of size `s = 3,4,5` these lines have `6·binom(s,2)` incidences. Subtract `s(s−2)` repeats at the chosen points and `3·binom(s,4)` at external crossings of disjoint pairs. Three such lines cannot meet outside the arc with fewer than six endpoints. Thus the respective numbers of extensions are 16, 6 and 1. Divide at each step by the new size to account for every possible last point.

**One triple.** On the six secants of a four-arc there are `6·4 − 2·3 = 18` external points belonging to exactly one secant. Adding one creates a single triple, and each resulting set has three choices of last point. This gives `15500·18/3 = 93000` five-sets. Each has eight lines through pairs. Their union has `8·6 − 3·2 − 2·3 − 7 = 29` points. Indeed three chosen points lie on three of these lines each, the other two on four each, and `binom(8,2) − 3·binom(3,2) − 2·binom(4,2) = 7` line pairs meet externally. No three meet externally. This leaves two choices for a sixth point preserving just one triple, and again three choices for the last point, now off the triple. The count is `93000·2/3`.

**Two triples on seven points.** The triples must share a point. Otherwise projection from the seventh point between their two lines is a bijection fixing the intersection. Among the five remaining points of the second line, the three projected points and the three selected points must meet, giving another triple.

Delete the unique shared point to get a six-arc. For such an arc let `nᵢ` count external points lying on exactly `i` secants. No more than three secants can pass through an external point. There are 25 external points, 60 external incidences and 45 external crossings of unordered pairs of secants. Hence

```text
n₀ + n₁ + n₂ + n₃ = 25
     n₁ + 2n₂ + 3n₃ = 60
           n₂ + 3n₃ = 45.
```

Subtract to obtain `n₁ + n₂ = 15`. Then `n₃ ≤ 10` from the first line and `n₃ ≥ 10` from the third. There are exactly 15 choices on two secants, giving `3100·15 = 46500` sets.

## Translate to the affine table

A rectangle of height `h` and width `w` has at least `w+1` projective lines disjoint from its points, including infinity. Dually its `w` lines together with infinity miss at least `h` projective points, all affine. Both bounds are equalities when both sides are closed.

For `h = 1,…,8` the bounds above give maximum widths `24,19,15,12,10,9,7,6`. At heights 9 and 10 the width is at most 5 by the dual seven-point bound. For widths `4,3,2,1` the dual formula gives height at most `11,13,16,20` respectively. Thus the following table exhausts the possibilities of area at least 45.

Select from the previous table directly for heights up to 7, and in the dual plane for heights at least 8. In the direct count the line at infinity must be one of the `m` disjoint lines. In the dual count the dual point representing infinity must belong to the chosen set of size `s = w+1`. Invertible linear maps in three coordinates act transitively on projective lines and on projective points, since a nonzero vector or covector can be extended to a basis. Double counting thus gives factors `m/31` and `s/31` respectively.

| Original h × w | Count computation | Total | Avoid a fixed point | Contain it |
|:---|:---|---:|---:|---:|
| 3 × 15 | 3875·16/31 | 2,000 | 1,760 | 240 |
| 4 × 12 | 15500·13/31 | 6,500 | 5,460 | 1,040 |
| 5 × 9 | 93000·10/31 | 30,000 | 24,000 | 6,000 |
| 5 × 10 | 18600·11/31 | 6,600 | 5,280 | 1,320 |
| 6 × 8 | 62000·9/31 | 18,000 | 13,680 | 4,320 |
| 6 × 9 | 3100·10/31 | 1,000 | 760 | 240 |
| 7 × 7 | 46500·8/31 | 12,000 | 8,640 | 3,360 |
| 8 × 6 | 46500·7/31 | 10,500 | 7,140 | 3,360 |
| 9 × 5 | 62000·6/31 | 12,000 | 7,680 | 4,320 |
| 10 × 5 | 3100·6/31 | 600 | 360 | 240 |

In each count we took the whole opposite side. No extra point or dual point can be added without losing a disjoint line. The bounds for the next size are strictly smaller, except for five points with a triple. There the triple persists, so six points miss at most nine projective lines. This proves closure and excludes multiple counts. Translations of the affine plane give the last column as `h/25` times the total, for any fixed point.

After erasing that point, only the `6 × 9` and `10 × 5` rows in the last column still have at least 45 cells. The former lose a point of a six-arc and gain one line upon recomputing common columns. The latter retain five columns, already the maximum for nine surviving points.
