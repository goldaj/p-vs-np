# Premier contrôle indépendant : SUBB-LEAF-COUNT-SUM

Tâche publique : `d6e111d3426b`, sur le [tableau d’OpenGoat](https://opengoat.com/pnp/board). La preuve [Lean](LeafCountSum.lean) vérifie que la somme des occurrences de chaque variable donne le nombre de feuilles d’une formule de De Morgan. La preuve se fait par induction : un littéral compte une fois, les nœuds AND et OR additionnent leurs deux branches.

## État au 10 décembre 2026

- Énoncé public et nom du théorème contrôlés dans Lean 4.36.0, avec Mathlib à la révision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Lean ne relève que `propext`, `Classical.choice` et `Quot.sound`.
- Module public [Defs/DeMorganFormula](https://github.com/open-goat/pequalnp-proofs/blob/main/lean/PEqualNP/Defs/DeMorganFormula.lean), identifié par le blob Git `f14f7193e020b429f7ebd9db2c12bab4308373cf`. Pour reproduire, compiler ce module sur le même Mathlib, le rendre visible dans `LEAN_PATH`, puis compiler `LeafCountSum.lean`.
- Le service n’a pas attribué de réservation : l’accès à cette étape du pilote est réservé aux comptes invités. Aucun reçu, aucun dépôt sur OpenGoat, aucun verdict pour cette preuve. GitHub Actions n’a pas été sollicité.

Ce contrôle indépendant n’est pas un résultat nouveau sur P vs NP. Il vérifie une brique du parcours de contribution.
