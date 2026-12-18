# Fixed-coordinate queries on a Boolean weight slice

Let f be any labeling of all binary strings of length N and weight W. Define i~j when the transposition of coordinates i,j preserves f everywhere. This is an equivalence relation: products of label-preserving permutations preserve the label, and (ik)=(ij)(jk)(ij).

**Exact fixed-set query count = N minus the largest transposition class.** A fixed queried set Q suffices iff all unread coordinates belong to one class. If two unread coordinates admit a label-changing swap, the two strings have indistinguishable answers on Q. Conversely any two completions agreeing on Q have the same residual weight, so one can reach the other by repeatedly swapping one unread 1 with one unread 0. Each swap preserves the label. [FixedReads.lean](FixedReads.lean) checks this sufficient direction by strong induction on the difference of the two finite sets; no `sorryAx` and no OpenGoat submission. The converse and formula are the separate argument above.

## Addressing separation

Take b≥4 address bits, m=2^b data bits, N=b+m, and W=floor(N/2). Label an input by its addressed data bit. Reading the address then the data uses b+1 adaptive queries. Every transposition is label-changing on some balanced-slice input:
- For two data positions, address one of them and make their values differ.
- For two address positions, use distinct bits there and give the original and swapped addresses opposite data values.
- For an address/data swap, choose an address A for which both A and the address after flipping the chosen address bit avoid the swapped data position. Its data value can be set opposite to the chosen address bit while assigning opposite outputs at the original and flipped addresses.

Only a bounded number (at most three) of data bits are prescribed; there is enough slack to fill the rest to W. Hence any fixed-set decision needs N−1 reads. A depth-b binary decision tree uses at most 2^b−1 distinct queried coordinates across all nodes; querying all those coordinates nonadaptively would contradict the static bound. The exact adaptive cost is b+1. The ratio is asymptotically maximal: any depth-d tree gives a fixed-set strategy reading at most min(N−1,2^d−1), so the ratio is at most (1+o(1))N/log₂N as N grows.

The verifier exhaustively checks the fixed-set formula on all finite labelings of slices in dimension at most five and constructs witnesses for every pair for b=4,5,6. The proof, not the finite checks, gives the general statements. These are deterministic exact query costs on the full weight slice, not FBDD sizes or claims about P vs NP.
