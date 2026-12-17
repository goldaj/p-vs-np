# Fixed crossing-matrix maxima through rank 64

This English note follows [clean-edge quantitative slack](CLEAN_EDGE_SLACK_AND_ODD_RANKS.md). It determines the following maxima, all attained by a rank-(r−4) witness plus a disjoint rank-four Fano block:

| Rank | 52 | 53 | 54 | 56 | 57 | 58 | 60 | 61 | 62 | 64 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Maximum ones | 273 | 276 | 282 | 294 | 297 | 303 | 315 | 318 | 324 | 336 |

We also get upper bounds 267, 288, 309 and 330 at ranks 51, 55, 59 and 63, respectively; no equality claim for these four.

## Connected dimension decision

As ranks increase through 64, any candidate E above the claimed upper has no leaf: E−3 exceeds the preceding rank upper. It has no overlapping degree-two supports: E−9 exceeds the rank-two-less upper. Check the lowest E in each candidate range in the table; monotonicity handles the rest. The stronger connected bound is 198A+10B≤339r+5E. Each shore has at least ceil(E/3) vertices. The only candidate ranges not excluded by this simple test are the starred odd rows, where applying the bound in both orientations forces the stated square.

| Rank | Excess E allowed by the universal ratio | Minimum shore | Connected outcome |
|---:|---:|---:|---|
| 51 | 268 | 90 | excluded |
| 52 | 274 | 92 | excluded |
| 53 | 277–279 | 93 | 93×93 only, below |
| 54 | 283–284 | 95 | excluded |
| 55 | 289 | 97 | excluded |
| 56 | 295 | 99 | excluded |
| 57 | 298–300 | 100 | 100×100 only, below |
| 58 | 304–305 | 102 | excluded |
| 59 | 310 | 104 | excluded |
| 60 | 316 | 106 | excluded |
| 61 | 319–321 | 107 | 107×107 only, below |
| 62 | 325–326 | 109 | excluded |
| 63 | 331 | 111 | excluded |
| 64 | 337 | 113 | excluded |

As in the preceding note, the two-block partition recurrence with the known upper sequence returns exactly, in order from 51 to 64:
`267,273,276,282,288,294,297,303,309,315,318,324,330,336`.
This is an upper-only step for odd 3-mod-4 ranks; the displayed witnesses are for the other ranks.

## Three square cases

At r53,57,61 the forced shore sizes give pmax=39,42,45 respectively. Applying the private lower bound and 5p≤61pmax−42r yields p in 27–30, 29–33 and 31–36, hence s in 9–12, 9–13 and 9–14. The margin 61s−14(3q−p)=5s−42. For s≤13 it is <26, forcing pure q–q highs (a=s), and x≤p+g gives g≥2a+3. This pure case also covers a=14 if there is no other defect.

For a≤14, clean-edge capacity gives 2a−1≤q0≤2a: 4a+14g≥32a+42, and dropping two endpoints would give upper 37a−32, too small. When q0=2a, the highs form a matching. With D=2q0−2g+g1≤g1−6, at least g1−D≥6 protected–unprotected edges have two clean endpoints. The clean-edge lemma assigns them to distinct pairs of dirty unprotected vertices with one good neighbor, at most D/2≤4 of them. A clean twin cannot escape because every unsaturated vertex already has a q–q high and at least one private high. When q0=2a−1 there is exactly one degree-two vertex in the q–q graph. It is dirty, and at most D+1 edges touch a dirty endpoint. Now D≤g1−8, so there are at least seven clean protected–unprotected edges and again at most D/2 such failures. The same charge is injective because the selected clean endpoint has q–q degree one.

The only extra r61 case is p31 at E321, cubic 107×107, s14 and margin28. Low private pairs are absent by cubicity, and the margin admits only a=13 with one other L incidence b=1 if it is not pure. Now x=63 forces g≥32. Capacity with q0≤27,g1≤14 has just two units of slack; hence g=32,q0=27,g1=14. The 13 q–q edges have distinct endpoints. The sole extra unsaturated vertex is protected, and all 27 unsaturated vertices have two private highs. D=4, so at least nine of the edges are clean protected–unprotected, but no more than two can use dirty pairs. A twin with no q–q high would have to be the exceptional heavy vertex, impossible because that vertex is protected and the twin must be unprotected. A twin with a q–q high cannot match a vertex with zero private highs. This proves the final exclusion.

Only fixed matrices are in scope. This is written mathematics, not an OpenGoat hand-in or a fully formalized result.
