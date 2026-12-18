# Rank of the 1,000 ellipse rectangles of AG(2,5)

The matrix has 1,000 rows, one per affine image of the oval x²−2y²=1 together with its nine external lines, and 600 columns, one per nonincidence (point,line) cell. A row is the 0/1 indicator of the corresponding 6×9 rectangle. Its rank over Q is **420** (cell nullity 180). The result refers to these ellipse rectangles only, not the complete family of maximal boxes. It does not settle a cover-number question.

## Exact decomposition and arithmetic

Enumerate the 480 invertible linear maps and deduplicate the images of the zero-centered ellipse; there are 40. The center is the average of the six points, since 6 is invertible in F₅, and a nonzero translation cannot fix an oval because its point orbits have length five. Thus the 25 translates yield 1,000 distinct rectangles. Every cell is a translate of a unique origin cell indexed by one of six line directions and one of four nonzero offsets. These two free actions decompose the linear mapping into 25 frequency blocks, each 40×24, after a field extension adjoining a fifth root of unity ζ.

For a centered oval, a block entry sums the character values of all points of its cells in that direction/offset class. Exact elimination gives:

| Translation character | Block multiplicity | Matrix used for exact integer elimination | Rank over its block field |
|---|---:|---|---:|
| Zero | 1 | Original 40×24; entries are integer counts | 12 |
| Nonzero | 24 | 160×96 rational representation of ζ multiplication | 17 |

A single nonzero character suffices: the full linear group preserves the incidence matrix and transports all nonzero characters transitively. For the representative character ζ^(point x-coordinate), the expanded block treats multiplication by each entry as a four-dimensional Q-linear map on the basis 1, ζ, ζ², ζ³. This uses the relation ζ⁴=−1−ζ−ζ²−ζ³. Integer fraction-free elimination gives rank 68 for the expanded block, so its extension-field rank is 17. The full rank is 12+24·17=420. Extension of scalars preserves rank.

Run `node character-rank.mjs` to reproduce the two exact ranks; the code checks every fraction-free division and uses BigInt. Independently, full 1,000×600 modular Gaussian elimination gives ranks 396, 390, 397, 420, 420 for primes 2, 3, 5, 7, 11 respectively. The 7 and 11 ranks alone certify only a characteristic-zero lower bound. Neither computation is a Lean certificate, venue submission, or proof of a minimum cover.
