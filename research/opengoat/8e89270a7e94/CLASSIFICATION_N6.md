# Complete signed-probe mask classification for simple graphs on at least six vertices

The probe model has one row per edge and one per surviving singleton. A label is a vertex or the null label, together with a Boolean relative sign. A bad mask makes some pair of distinct signed labels disagree on at most one probe. The table covers all cases; references give the individual proofs.

| Graph case | Inclusion-minimal masks | Witnesses at each mask |
| --- | --- | --- |
| At least one isolated vertex | Empty mask only | Equal-sign null/isolated-vertex pairs, one per isolate |
| No isolates, at least two leaves | The singleton deletion of each leaf | Null/leaf with equal signs, plus equal-sign endpoint pair if its edge is isolated |
| Exactly one leaf | Delete that leaf. Also one additional mask exactly for the pendant K2,n−3 family. | Equal-sign null/leaf at the singleton. In the exceptional extra mask, opposite signs on the two anchors. |
| No isolates or leaves | At most one qualifying anchor pair. If it has zero edge mismatches, delete all outside singletons but one; if it has one, delete all outside singleton rows. No masks if no such pair. | Opposite signs on the unique anchor pair. |

If there is an isolate, null and that vertex differ on exactly its singleton at the empty mask; distinct equal-sign vertex labels differ on both singleton rows. Our dimension bound excludes opposite signs at the empty mask because there are at least n−2 outside singletons. Equal base labels with opposite signs disagree on every singleton.

For the other rows see the [multiple-leaf theorem](MULTIPLE_LEAVES.md), [arbitrary-density one-leaf theorem](ONE_LEAF_ARBITRARY_DENSITY.md), and [leaf-free theorem](NO_LEAVES.md). The multi-leaf proof assumed at least four edges; at n≥6 the only no-isolate exception below four edges is the three-edge perfect matching at n=6. Retaining all leaf rows there rules out an opposite-sign witness because at least four singleton positions disagree; within a singleton deletion at least three still disagree. Equal-sign fibers are exactly null/leaf and the endpoints of its isolated edge as in the multi-leaf proof.

The arbitrary-density exception has 2n−5 edges rather than n at all n≥6. The smaller n-edge calculation and its finite checks remain [in the original note](README.md). This is a closed classification for this signed probe model, not a resolution of P vs NP, a Lean verification, or an OpenGoat submission.
