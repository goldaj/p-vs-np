# Complete six-wire F3 obstruction for faithful three-color copy

**Computer-assisted finite result, not Lean-verified and not submitted to OpenGoat.** No matchgate signature over F3 lies in the orbit of the faithful three-color, three-port copy tensor with two binary modes per port, under independent invertible GL4 transformations of the ports, for any external wire order. More generally, replacing each port by any three linearly independent vectors in F3^4 does not help. This does not claim higher-width interleaving, odd fields other than F3, or arbitrary gadgets.

## Exhaustiveness

1. A nonzero matchgate obeys parity. Flip the bits of a nonzero entry to the empty word and scale it to one. These operations are independent within ports and preserve the identities. The normalized even Pfaffian chart is uniquely determined by the skew matrix of its 15 two-entry coefficients via the standard matchgate recursion (no division except normalization by a nonzero element). Hence exactly 3^15 = 14,348,907 charts cover every relevant signature, possibly with repetitions in the unnormalized set. [Primary chart reference](https://arxiv.org/abs/1303.6729).
2. The 15 pairings of six circular wire positions into three two-wire ports give every order up to naming ports and their internal vector bases. Eleven include an adjacent port, already excluded by the [contiguous rank power-of-two result](PFAFFIAN_CONTIGUOUS_CUT.md), since a faithful port flattening has rank three. Cyclic rotation only gives local signs on the normalized even Pfaffian chart. The remaining four explicit port partitions are in the code and table below. Rows of a port flattening split into two blocks by parity; the rank is the sum of their ranks.
3. For each chart with all three port ranks equal to three, its two-port support is a three-dimensional space of 4×4 matrices. Under faithful local embeddings of color copy it is the image of the span of three independent matched diagonal pure tensors. It must therefore have exactly three projective rank-one lines and these lines must span the space. The code row-reduces its four slices to a basis and tests all (3^3−1)/(3−1)=13 projective coefficient vectors. A failed necessary test suffices to exclude a chart. We do not infer sufficiency from passing it.

| Port pairs (zero based) | All three port ranks 3 | Passing all rank-one line tests |
|---|---:|---:|
| (0,2), (1,4), (3,5) | 5,280 | 0 |
| (0,3), (1,4), (2,5) | 5,088 | 0 |
| (0,3), (1,5), (2,4) | 5,280 | 0 |
| (0,4), (1,3), (2,5) | 5,280 | 0 |

Rank-three cut tests alone are insufficient. For example take a 6×6 skew matrix with upper entries 01, 02, 03, 05 and 14 equal to one, and others zero, with port partition (0,3),(1,4),(2,5). All three ranks are three over every odd-characteristic field. In the middle port, use coefficients a,b,c for its nonzero slices. The remaining 4×4 block has rows (a+c,0,0,0), (b,a−c,a+c,0), 0, (a−c,0,0,0). For (a,c) nonzero the first-column-only row and the off-column row component both survive, giving rank at least two. Only (a,c)=(0,0) gives one rank-one line rather than three.

Reproduce twice on an ordinary CPU:
```sh
g++ -O3 -std=c++17 -Wall -Wextra -Werror census_f3_copy.cpp -o census
./census
```
Recorded [output](counts_f3_copy.txt). SHA-256 source 37f186f03b43918663463c593137b10f775ff3c73eba54a46eddd9b81d52e69b; output 738c3de95ef86a2de4e821e5d59d9b07da95fb0785027a271b12107e3e5a3e24. The exact full run was repeated after harmless warning cleanups; outputs were identical.
