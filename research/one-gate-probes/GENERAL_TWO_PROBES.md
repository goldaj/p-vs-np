# The exact two-probe frontier for all n≥5

In the [one-gate completion game](REPORT.md), the sharp worst list size with two queries is **n(n−2)** for every n≥5. This supplements the exact n=5 result and the general q=0,1 values; it does not claim the general higher-q frontier or constitute a separate OpenGoat submission.

## Pair response counts

Given two distinct input rows, let a,b,c,d count coordinates of types 00,01,10,11, respectively. Directly counting constants, projections, negations, and binary AND/OR on distinct inputs gives the four function counts
```
00: 1+d+a n+b c        11: 1+a+d n+b c
01: c+b(n−c)           10: b+c(n−b).
```
For example, the ORs giving 00 choose two 00 coordinates; the ANDs giving 00 are those whose pair is contained in neither row's support. Combining with constants and literals simplifies to the first formula. For 01, the ORs choose a pair contained in the 00/01 coordinates with at least one 01, and the ANDs choose a pair contained in 01/11 with at least one 01; adding b projections and c negations simplifies to the stated formula.

Let K=n(n−2). A pair is **bad** if any count exceeds K. The exact characterization is
```
a≥n−2 or d≥n−2 or b≥n−1 or c≥n−1.
```
For 00, if h=n−a≥3 then d+bc≤max(h,h²/4), by maximizing d+(h−d)²/4 on [0,h]. The resulting upper bound 1+n(n−h)+max(h,h²/4) is convex in h, so its maximum is at h=3 or h=n, and both endpoints are at most K for n≥5. For a≥n−2 the 00 count exceeds K immediately. The 11 case is dual. For 01, if b≤n−2 then b(n−c)+c≤bn for b≥1, and b=0 gives at most n. If b≥n−1, then c≤1 and the count strictly exceeds K. The 10 case is symmetric.

## Arbitrary masks: upper bound

If the specified set has a good pair, query it and output one filling per surviving specified pattern; the raw function counts already bound that by K. Otherwise every distinct pair in the specified set is bad.

* There is at most one central row (weight 2 through n−2): two different central rows cannot meet any of the four bad conditions. A row of weight between 3 and n−3 has no bad partner at all. For a central row of weight 2, its bad partners must be supported inside its two ones, so the set has at most four rows. The weight n−2 case is dual. Two probes in such a set leave at most four distinct specified patterns.
* With no central row, only weights 0,1,n−1,n remain. A singleton and a co-singleton form a bad pair exactly when they are complements. Thus a mask mixing both types again has at most four rows.
* If only singletons and extremes are present, there is nothing to show when fewer than two different singletons are specified (at most three rows). Otherwise query two singleton rows. Even in the superset of every singleton and both extremes, the number of specified patterns in the 00 branch is choose(n−2,2)+n: constant zero, n−2 remaining projections, one common AND pattern, and the ORs avoiding both queried coordinates. Each other branch has n patterns. All these counts are at most K, and restricting to a submask cannot increase the projected count. The case with co-singletons and extremes is dual.

This only uses projected specified patterns for the final lists, not an assumption that all functions are distinguishable on every mask.

## Matching lower bound

Specify all singleton and all co-singleton rows, leaving all weight-two rows blank. Both projections on the one-gate family are injective as in the main report. If the first query is the singleton e_i, answer zero. A second singleton gives at least K+2 surviving functions in the 00 branch. Querying the complementary row 1−e_i gives K+2 in the 01 branch; querying another co-singleton gives K in the 01 branch. These counts follow from the pair formulas. If the first query is a co-singleton, dualize and answer one. Thus every two-probe tree has a transcript with at least K distinct required blank fillings. Combined with the upper bound this proves equality.
