# Five additional exact odd cyclic pin minima

For odd cyclic exact-width-four pin covers, the minimum at lengths 47, 49, 51, 53 and 55 is exactly 3n. We reran the [directed-cycle certificate](README.md) using the existing deterministic walk seed and unchanged search budget with only the length list extended. Each enumerated zero-offset triple is independently excluded by the short-cycle test or by an empty intersection of four-position shapes across explicitly checked directed cycles. The matching construction is unchanged.

| n | Offset classes | Short-cycle exclusions | Rejected total | Witness cycles after easy test | Exact minimum |
|---:|---:|---:|---:|---:|---:|
| 47 | 330 | 70 | 330 | 2030 | 141 |
| 49 | 416 | 88 | 416 | 2112 | 147 |
| 51 | 640 | 194 | 640 | 2849 | 153 |
| 53 | 425 | 80 | 425 | 2306 | 159 |
| 55 | 638 | 123 | 638 | 3435 | 165 |

Reproduce with `node certify.mjs` (extended checker [pinned at f5d37023](https://github.com/goldaj/p-vs-np/commit/f5d37023ff586e123ad0f5a8848268f813fd646c)). This is an exact finite cyclic result, not a proof for every odd length, not an unrestricted CNF result, and not certified in Lean or submitted to OpenGoat.
