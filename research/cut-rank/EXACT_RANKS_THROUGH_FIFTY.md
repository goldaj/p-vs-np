# More exact fixed-matrix ranks: 29 and the 2-mod-4 family through 50

In the same C4-free subcubic binary-matrix class, **rank 29 has 150 ones at maximum**. Rank 25 plus Fano attains it. At E151–152 (the only excess values allowed by [1017/193](GENERAL_CROSSING_BOUND_1017_193.md)), there are no leaves by exact rank 28, and overlapping degree-two supports contradict the rank-27 upper bound 141 from below. Both shores have at least 51 vertices, so [quantitative slack](QUANTITATIVE_PRIVATE_SLACK.md) gives 1632≤51·29+152=1631 in a connected graph, impossible. The proper-component calculation is listed below.

**Ranks 30,34,38,42,46,50 have exact maxima 156,177,198,219,240,261**, respectively. Induct from [rank 26 =135](RANK_TWENTY_SIX_EXACT.md) using one rank-four Fano block for each increase by four. For r=4k+2 with 7≤k≤12, any excess E≥21k+10 has E≤21k+11 by the ratio. A leaf would leave at least 21k+7 ones at rank at most 4k+1, where the ratio gives at most 21k+6. Overlapping degree-two supports would leave at least 21k+1 at rank at most 4k, whose exact maximum is 21k. Both shores have at least 7k+4 vertices; connected slack compares 224k+128 against at most 225k+113, impossible for k≤12. The disconnected upper bounds match the witnesses.

Two interim rank bounds used in the arithmetic:

- Rank 27: the universal inequality permits E142. There are no leaves by rank 26≤135 and no overlapping degree-two supports by rank 25≤129. Shores of at least 48 violate the connected dimension inequality; disconnected max is 141. This gives rank 27≤141, not exact.
- Rank 31: the universal inequality permits E163. No leaves by rank 30≤156; no overlapping degree-two supports by rank 29≤150. Shores of at least 55 give dimension requirement at least 1760, above 51·31+163=1744. Disconnected max is 162, hence rank 31≤162.

## Disconnected arithmetic

Any disconnected matrix can be divided into two blocks of positive ranks; if u(i) are upper bounds for lower ranks, the maximum for that split is at most max_i(u(i)+u(r−i)). The computation in increasing rank order is:

```python
u = [0,3,6,12,21,24,30,33,42,45,51,54,63,66,72,75,84,87,
     93,99,105,108,114,120,126,129,135]
sharpened = {27:141, 29:150, 30:156, 31:162, 34:177, 38:198,
             42:219, 46:240, 50:261}
for r in range(27,51):
    d = max(u[i]+u[r-i] for i in range(1,r))
    if r in sharpened:
        assert d == sharpened[r]
    u.append(sharpened.get(r, (1017*r)//193))
```

All arguments are for fixed subcubic matrices. The graph arguments are written proofs, not Lean formalizations, OpenGoat hand-ins, or complexity-class separations.
