# Using the clean-edge bound inside quantitative private slack

Retain the notation of [quantitative private slack](QUANTITATIVE_PRIVATE_SLACK.md) and [the clean-edge estimate](GENERAL_CROSSING_BOUND_1017_193.md). In particular y=a counts full q–q pairs. From

`4a+14g <= 16q0+5g1`, `q0 <= 2a+2d+b+kp`, and `g1 <= a+2d+b+kp`,

one obtains `14g <= 33a+42d+21b+21kp`. Use the incidence identity for x, x≤p+g+t, and t≤ks:

`14(3q−p) <= 61a+70d+35b+35kp+14ks <= 61s.`

Every positive d, b, kp, or ks costs at least 26 in the last inequality relative to 61s (s=a+2d+b+kp+ks). Substituting q=r−p and s=pmax−p gives **5p≤61pmax−42r**. In connected non-Fano leaf-free matrices with disjoint deficient supports on shore A, include all those rows in a basis as before. Since pmax=6r−3A and p≥2B−(3r−3A+E), obtain **198A+10B≤339r+5E**.

## Exact fixed-matrix ranks

| Rank | Exact maximum | Lower witness |
|---:|---:|---|
| 33 | 171 | rank 29 plus Fano |
| 37 | 192 | rank 33 plus Fano |
| 41 | 213 | rank 37 plus Fano |
| 45 | 234 | rank 41 plus Fano |
| 49 | 255 | rank 45 plus Fano |

In each case exclude excess E by the same pattern. A leaf contradicts the preceding rank upper bound after losing at most three ones. An overlap of degree-two rows contradicts the rank-two-less upper bound after deleting at most nine ones. The intervening rank upper bounds needed are r35≤183, r39≤204, r43≤225 and r47≤246: the sole larger possibilities allowed by the universal ratio are 184,205,226,247, respectively. All four are leaf-free with disjoint deficient supports by the previously established lower-rank bounds, and their minimal shores 62,69,76,83 violate 198A+10B≤339r+5E. Disconnected bounds are checked below, in increasing order.

At ranks 33 and 37 that inequality excludes every connected excess value, with shores at least 58 and 65, respectively. At ranks 41,45,49 any connected excess still possible has shores 72×72, 79×79 or 86×86, respectively. E214/215 at rank 41 and E235 at rank 45 are already excluded. The remaining cases yield these values of (p,q,s), from the private lower bound and 5p≤61pmax−42r:

| Rank | Excess E | Remaining triples (p,q,s) |
|---:|---:|---|
| 41 | 216 | (21,20,9) |
| 45 | 236 | (24,21,9) |
| 45 | 237 | (24,21,9), (23,22,10) |
| 49 | 256 | (27,22,9) |
| 49 | 257 | (27,22,9), (26,23,10) |
| 49 | 258 | (27,22,9), (26,23,10), (25,24,11) |

For every triple the margin 61s−14(3q−p) is 3, 8, or 13 according to s=9,10,11, below the cost 26 for any non-high defect. Consequently a=s and d=b=kp=ks=0. In each row, x=3q−2a and x≤p+g force g≥2a+3. Then 4a+14g≤16q0+5g1, q0≤2a and g1≤a imply q0=2a and g=2a+3: losing one unsaturated vertex or adding one good row costs more than the maximum slack 5a−42 (at most 13).

The a high q–q edges therefore form a matching covering every unsaturated q vertex, each of which has two private highs. At least g1−D=6 edges meet a protected endpoint and have two clean endpoints, since D=2q0−2g+g1=g1−6 bounds the number of dirty vertices. The [clean-edge argument](GENERAL_CROSSING_BOUND_1017_193.md) forces each of the six edges to use either two unique dirty unprotected endpoints with one good neighbor, or a clean twin. The second option fails: every unsaturated vertex already has a q–q high, and the twin's other endpoint would need zero private highs. Thus at most D/2≤2.5 edges are possible, a contradiction.

## Independent partition check

The previously published maxima and bounds through 50, with the new sharpenings inserted in order, yield disconnected upper bounds 171,183,192,204,213,225,234,246,255 at ranks 33,35,37,39,41,43,45,47,49, respectively. For reproducibility:

```python
u = [0,3,6,12,21,24,30,33,42,45,51,54,63,66,72,75,84,87,
     93,99,105,108,114,120,126,129,135,141,147,150,156,162,168]
new = {33:171,35:183,37:192,39:204,41:213,43:225,45:234,47:246,49:255}
for r in range(33,50):
    d = max(u[i]+u[r-i] for i in range(1,r))
    if r in new:
        assert d == new[r]
    u.append(new.get(r, {34:177,38:198,42:219,46:240}.get(r,1017*r//193)))
```

This is restricted graph mathematics, not an OpenGoat submission or a complexity-class separation. The combinatorial premises and matching exclusions have not been formalized in Lean.
