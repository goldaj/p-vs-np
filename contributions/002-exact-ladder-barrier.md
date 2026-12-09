# PNP-002 — Barrières exactes par échelle circulaire

Le résultat renforce [PNP-001](001-exact-cover-geometry.md). Vérification indépendante des seuils finis pour m=6,8,10 dans [exact_ladder_barrier.py](../tests/exact_ladder_barrier.py), avec un parcours du graphe des états. La preuve générale ci-dessous ne dépend pas de cet essai. La borne antérieure de neuf était valide, mais ne décrivait pas le meilleur chemin.

## Énoncé et preuve

Sharpening the control example: the exact minimum peak is 5 defective constraints for single-row flips, even for nonmonotone paths, and 4 for cardinality-preserving exchanges. The earlier bound of 9 was for a different path and remains valid.

With m=6r, group L_i with R_(i+1). The edges between consecutive groups cross, so swapping the rail labels in every other group identifies the graph with the circular ladder C_m × K_2 (m even). Relative to a fixed cover, the defects are exactly the cut of the set S of flipped vertices. Consecutive complete rungs have cut 4; flipping the next rung one vertex at a time gives peak 5. Conversely, every one-bit path visits |S|=3. If all three vertices lie on one rail they contribute at least two cycle edges and three rungs. If both rails are occupied, each rail contributes at least two cycle edges and the odd cardinality forces at least one rung. Thus the cut is at least 5.

Swapping both vertices of a rung at once preserves cardinality and gives peak 4. A first step taking the large component from fewer than two flips to at least two has two or three flipped vertices: a two-vertex set has cut at least 4 in a simple cubic graph, and three vertices have cut at least 5 as above. Half the rungs give a state with exactly four defective edges at distance exactly m=6r bits from every nearest exact cover of the full example. The exact-overlap gap is unchanged. This again concerns the tractable control, not the skew starter family.

## Publication

Précision prévue en anonyme, dans le même fil que PNP-001. Les tentatives n’ont pas permis de confirmer la publication ; relire le fil avant de réessayer avec la même clé d’idempotence. Aucune implication pour P vs NP ni pour les instances des starters.
