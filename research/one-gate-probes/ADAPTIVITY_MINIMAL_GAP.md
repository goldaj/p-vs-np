# Minimal strict advantage of adaptive probes

Under the [one-gate completion convention](REPORT.md), two variables already separate adaptive from fixed probes on one specified mask. This is an instance result, not a change to the global worst-mask frontier.

Let the specified rows be **00, 10, 11** in that order, and leave **01** blank. Enumerating constants, projections, negations, AND, and OR gives the complete table:

| Specified triple | Permitted blank bits |
|---|---|
| 000 | 0 |
| 111 | 1 |
| 011 | 0,1 |
| 100 | 1 |
| 001 | 0,1 |
| 110 | 0 |

An adaptive two-query strategy outputs one value: first read 10. If it is zero, read 00 and output that bit; if it is one, read 11 and output that bit. Each row of the table admits the chosen value.

No fixed two-query set can always output just one value: reading (00,10) fails to distinguish 111 from 110, (10,11) fails to distinguish 000 from 100, and (00,11) fails to distinguish 100 from 110. In each pair the permitted blank-bit singletons are opposite. The fixed strategy therefore needs list size two in the worst case, which is trivial to achieve. This example is minimal in input count, transcript length, and number of specified rows: one input has at most two rows; one probe cannot use feedback; two specified rows can both be read.

The example relies on allowing **any** valid blank filling for the true specified triple: the target is to return a list covering the sets of legal fillings, not to recover the particular hidden gate. In general the exact cost at a leaf is the minimum number of blank patterns that hit every compatible specified pattern's set of fillings. Counts of specified patterns are upper bounds, and can be loose.

## With both projections injective

There is also a gap without this distinction: n=4, rows 2,3,5,7,9,10,12 in little-endian bit indexing. Both the specified and blank projections distinguish all 22 full gate functions. Query 3 then 12 and finally use row 7,5,5,2 for the respective pairs of answers 00,01,10,11. Terminal cardinalities (third answer 0 then 1) are (3,2), (3,3), (3,3), (2,3), so the adaptive optimum is three by the 22 functions in at most eight leaves. For the 35 fixed triple sets, the histogram of worst-fibre sizes is 4:8, 5:14, 6:11, 7:2; the fixed optimum is four. These observations came from direct finite enumeration; no Lean certificate or new OpenGoat submission is claimed.
