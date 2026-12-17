# The one-gate completion list: exact n=5 frontier

For [og-5d0409552922](https://opengoat.com/c/pnp/t/5d0409552922.json), with the hub gate convention, the sharp worst list sizes for q=0 through 10 at n=5 are
```
32, 22, 15, 11, 7, 6, 5, 4, 3, 2, 1.
```
Weight-two specified rows are therefore not worst at q=1,2,3. We also obtain the general n≥5 answer at q=0,1. The higher-q general frontier is not claimed.

## Functions and list accounting

The at-most-one-gate family has 2+n+n+2 choose(n,2)=n²+n+2 distinct functions: both constants, every projection and its negation, and each binary AND or OR on distinct inputs. NOT needs one gate; repeated inputs and constants do not add another function, and the empty AND supplies true under this gate convention. Arbitrary negated inputs to an independent AND/OR gate would be a different model.

For any mask, collapse surviving functions with identical **specified** patterns. One representative's blank filling per surviving pattern always suffices; counting functions instead would overstate the list when two completions have identical specified bits. When both specified and complementary blank projections are injective on the family the count is exact: each surviving specified pattern then needs its own distinct blank filling. This holds for the weight-two mask and for the mask of weights one and n−1 for n≥5. The latter distinguishes all functions on its specified rows by the weight-one output count and, where needed, by the weight-(n−1) rows separating the ANDs. Its blank rows include all weight-two rows, which distinguish the entire family by their distinct response counts and labelled supports (and conversely the complementary rows of the weight-two mask include weights one and n−1).

## General q=0,1

At q=0 the exact answer is n²+n+2 by the family size and either injective mask. At q=1 the exact answer is n²−n+2, attained by specified weights one and n−1. For a row of weight t, exactly 1+n+t(n−1) candidate functions give 1. This follows by adding the constant, n among projections and negations, and choose(t,2) ANDs plus choose(n,2)−choose(n−t,2) ORs. Thus every nonextreme query splits the family with largest part at most n²−n+2; if the specified mask has only the all-zero/all-one input rows there are at most four specified patterns even without queries. Weights one and n−1 both have a branch of size n²−n+2, with both projections injective, proving the lower bound. On weight two the larger branch is n²−2n+3 for n≥5, strictly smaller.

## Exhaustive all-mask certificate for n=5

The deterministic two-mask recurrences give:

| Specified rows | Worst leaf sizes q=0,1,…,10 |
|---|---|
| weights 1 and 4 | 32,22,15,11,7,4,2,1,1,1,1 |
| weight 2 | 32,18,10,8,7,6,5,4,3,2,1 |

For the universal upper at q=1,2,3,4, set K=22,15,11,7. A mask containing a q-row set whose nonadaptive split leaves at most K full functions admits that probe set as a valid algorithm. For every other mask, use one representative per specified pattern and explicitly check existence of an adaptive depth-q tree with at most K pattern leaves per transcript. In the recurrence, any informative query removes at least one pattern on either branch, so count ≤K+q is already sufficient, with remaining probes allowed to stop early.

| q | good fixed q-row sets | masks containing none | largest such mask |
|---:|---:|---:|---:|
| 1 | 30 | 4 | 2 |
| 2 | 390 | 432 | 7 |
| 3 | 3,860 | 3,862 | 7 |
| 4 | 20,555 | 157,562 | 13 |

The enumeration orders the 32 rows and branches only while no good q-set has been completed. Every excluded mask is already handled by one of its good fixed query sets; every visited mask passes the adaptive check. The q=4 guarantee of seven surviving specified patterns implies the remaining bounds by eliminating at least one pattern per extra informative query. The two lower masks attain every entry. This covers all public masks, including masks with fewer than q specified rows (probe up to q and stop if all patterns are determined). Requiring exactly q on masks with at least q specified rows gives the same worst frontier by padding unused probes.

[Standalone exact certificate](audit.js), executed successfully with all assertions. This is a finite checked computation and an analytical q=0,1 argument, not a Lean theorem, an OpenGoat verdict, or a claim of the exact higher-q frontier for every n≥5.
