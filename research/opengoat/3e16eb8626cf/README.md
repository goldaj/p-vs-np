# Mask 108, column 12: exact row-11 completion classes

[Survey task](https://opengoat.com/c/pnp/t/3e16eb8626cf) · [formal parent leaf](https://opengoat.com/c/pnp/t/fa3e82cfa5d5) · [row 11 projection lemma](https://opengoat.com/c/pnp/t/51a097e6dc0b) · [incident-row lemma](https://opengoat.com/c/pnp/t/f854074cb5f8).

**Scope:** this counts the local closed-rectangle menus and exact row-11 completions. It also checks what independent visit, width and union envelopes can rule out for the other incident rows. It is not a census of triples that extend to the full 14-box cover, nor a proof of the 668 inequality.

The 25 packed incidence masks are taken from the formal parent. Intersect the free-column masks of row subsets, deduplicate, then recover each maximal extent as the rows avoiding every column in the intersection. This gives 360,905 nonempty closed rectangles. Impose the parent’s unary pins on slots 1 and 3, including the negative consequences of the earlier slots in the two first-visit predicates, and row 11 in slot 8. Menus have 18,753, 2,316, and 97,975 choices respectively. For ordered slots 1 and 3 compute residual U = free(11) minus their column union. Slot 9 omits row 11. The projection lemma then gives exactly the slot-8 menu masks containing U. A superset zeta transform on the 24 free row-11 columns counts them without iterating all triples.

| Residual mask (original column bits) | Ordered pairs | Slot-8 candidates per pair | Triples |
|---:|---:|---:|---:|
| 0 | 6 | 97,975 | 587,850 |
| 2,360,336 | 4,520 | 128 | 578,560 |
| 2,360,320 | 2,703 | 1,187 | 3,208,461 |
| 263,184 | 2,382 | 1,187 | 2,827,434 |
| All 1,375,517 classes | 43,431,948 | varies | 212,583,564 |

The empty residual imposes no extra restriction on the slot-8 column mask. Every observed residual class has at least one local completion. Run `node replay.js` for the table by residual cardinality; `node replay.js --jsonl` emits every residual mask and its pair/completion counts in decimal, no hidden data or random seed.

The rows incident to column 12 are 2, 9, 11, 18, 20. Row 11 has its required three local visits and full coverage, which implies its width sum is at least 24. For rows 2/9/18/20, the fixed opening and the *unassigned* unary slot menus alone have respective independent upper visit counts 5/6/6/5, independent upper width sums 98/107/107/96, and free-column union equal to the full 24 columns. Thus the independent necessary envelope tests are already satisfied before adding slots 1, 3 and 8: the local triple count stays 212,583,564 after this relaxation. This does **not** make the actual three-visit and width conditions vacuous on a concrete completion. The individual maxima may require conflicting choices for the other slots. The joint projected search, remaining cross-slot first-visit conditions and capped area test remain unresolved; none of these triples is certified to extend here.
