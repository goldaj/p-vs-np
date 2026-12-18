# Ten-versus-eleven support census

The ((10,11)) support-size case adds no odd-characteristic cut-rank drop in the ordered normalized pairing chart. This is a finite computational exclusion, not a Lean result or an OpenGoat submission.

## Coverage

Use the same connected-forest representatives and normalization as in [the nine-versus-eleven census](NINE_ELEVEN_CENSUS.md) and its cited ten-versus-ten audit. The bank generator constructs the ten-mask representatives of widths six and seven and the eleven-mask representatives of widths five through seven. Reversal of the combined order preserves rank (the phase change is a row/column scaling), and exchanging the two shores transposes the matrix. The scan enumerates the corresponding interleavings and exact integer minors; if the chosen rational maximal minor has an odd factor, the code checks that characteristic directly.

| Widths | Left banks | Right banks | Orders | Cases |
|---|---:|---:|---:|---:|
| 6+5 | 130 | 493 | 126 | 8,075,340 |
| 6+6 | 130 | 660 | 236 | 20,248,800 |
| 6+7 | 130 | 231 | 396 | 11,891,880 |
| 7+5 | 15 | 493 | 236 | 1,745,220 |
| 7+6 | 15 | 660 | 472 | 4,672,800 |
| 7+7 | 15 | 231 | 868 | 3,007,620 |

**49,641,660 cases.** Every selected maximal minor was an odd unit (a signed power of two); no odd prime needed a fallback rank calculation. A separate rerun of the bank generator produced byte-identical inputs.

## Reproduce

```sh
node ten_eleven_banks.js banks
g++ -std=c++17 -O3 ten_eleven_scan.cpp -o scan
for l in 6 7; do
  for r in 5 6 7; do
    ./scan "$l" "$r" "banks/L$l.txt" "banks/R$r.txt"
  done
done
```

Combining the earlier cases: an odd-characteristic drop needs at least nine masks per shore. A shore with exactly nine or ten masks now requires at least twelve on the opposite shore. The total is still bounded below by **21**, not 22: the nine-versus-twelve case remains open in this census. The known eleven-versus-eleven example is unchanged.
