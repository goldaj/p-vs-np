# At five active wires per shore and 11+11 masks, only characteristic three can drop rank

Use the normalized fixed-support Pfaffian model with zero cross-shore skew, as in [the sharp support threshold](SHARP_TOTAL_SUPPORT_THRESHOLD.md). This note adds the five-wires-per-shore restriction to both supports of cardinality eleven. It does **not** classify all charts at the threshold of 22, since 9+13, 10+12, and wider shapes of 11+11 are outside this run.

Each shore uses the [same 493-element support bank](NINE_ELEVEN_CENSUS.md), a superset of realized coefficient supports. Of the anchored interleavings, 66 remain after reflection. The scanner treats each 10×10 binary phase block exactly by fraction-free elimination and lists the odd primes dividing its chosen maximal minor. Only prime 3 appears; the minor magnitude in every such case is 192. Direct modular elimination checks all 558 possible cases over F3, and all 558 drop rank. The other 16,040,676 configurations have certified odd-unit maximal minors. The number 558 counts representative interleavings and bank pairs, not distinct gauge classes or actual skew matrices. For the upper direction the known [actual chart](FIELD_DEPENDENT_CUT_RANK.md) proves that a GF3 rank drop really can occur with unchanged support.

```sh
node ten_eleven_banks.js banks
g++ -std=c++17 -O3 eleven_five_prime_scan.cpp -o scan
./scan 5 5 banks/R5.txt banks/R5.txt
```

[Exact output](eleven_five_prime_metrics.txt). This is an exhaustive arithmetic check in the stated envelope, not Lean certification or an OpenGoat submission.
