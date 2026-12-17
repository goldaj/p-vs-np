# Seven inputs, five adaptive probes: the exact list size is 18

The lower bound is the usual [outer mask](LARGE_N_MANY_PROBES.md#outer-masks) (the rows of weights one and six). The canonical transcript gives zero on queried singletons and one on queried co-singletons. The surviving full one-gate functions count at least n(n−q)+floor((q−1)²/4)=18; the specified patterns and the complementary blank fillings are injective on the family. Hence an adaptive strategy cannot do better. The argument applies even if some probe positions use the same coordinate on the two sides. Balancing the number of probes between sides minimizes the canonical leaf when their index sets are disjoint.

The [enumeration](audit_seven_five.cpp) proves the matching adaptive upper bound. There are 128 possible rows and 58 full one-gate functions. A five-set is good if every answer fibre on the full family has size at most 18; masks containing such a set are done. The prefix search exhausts all remaining masks. Its node data are a partition of the 58 functions by their specified-output pattern on the current rows: appending one row splits each of the existing classes into its zero and one subsets. At most one representative of an equivalence class is used in the subsequent decision-tree search. The depth-five recursion accepts a query exactly when both branches can succeed, with a shortcut if the count is already at most 18 plus depth remaining.

Run in this directory:

    g++ -O3 -std=c++20 audit_seven_five.cpp -o audit_seven_five
    ./audit_seven_five

Verified census: 262,202,934 good and 2,363,466 bad fixed five-sets of C(128,5)=264,566,400. There were 88,227,746 visited no-good-five-set masks, maximum mask size 19. After representation merging and the count shortcut, 50,369,474 passed the explicit adaptive recursion. No omitted mask lacked a good five-set.

## Combined five-probe result

For n=5 the [original certificate](REPORT.md) gives 6; n=6 gives [11 and admits a different worst mask](FIVE_PROBES_SIX_INPUTS.md); n=7 gives 18 here; n=8 gives [28](FIVE_PROBES_EIGHT_INPUTS.md). For all n≥9 the [second-endpoint argument](MANY_PROBES_SECOND_ENDPOINT.md) and its larger-range predecessors give n(n−5)+4. Thus the same expression holds for all n≥7, with the distinct n=5,6 cases explicitly checked. This is a finite checked computation and a written synthesis; it is not Lean-certified or a second OpenGoat submission.
