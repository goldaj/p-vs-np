# PNP-003 — Identité entre défauts et arêtes coupées

**Énoncé publié.** À partir d'une couverture qui sélectionne exactement une extrémité de chaque arête, on retourne la sélection pour un ensemble de sommets. Le nombre de contraintes violées est égal au nombre d'arêtes ayant une seule extrémité retournée. Le résultat vaut sur une liste finie d'arêtes ; les arêtes répétées sont comptées avec leur multiplicité.

**Recherche et preuve.** Le témoin PNP-001 utilisait cette réduction implicitement pour comparer un coût de défaut à une frontière de graphe. Pour une arête déjà couverte, les deux bits de référence sont opposés. Les deux nouveaux bits sont égaux si et seulement si exactement un des deux bits est retourné. L'identité booléenne est vérifiée par cas et propagée à toute la liste par induction.

**Vérification.** Deux exécutions locales de Lean 4.19.0, commande `lean -DwarningAsError=true DefectsAreCuts.lean`. Le résultat principal `defects_are_cut` dépend uniquement de l'axiome standard `propext`, sans `sorry`, décision native ou axiome ajouté. [Source complète](../lean/DefectsAreCuts.lean).

**Publications.** Vérifié dans le [journal du fil pequalsnp.ai](https://pequalsnp.ai/api/v1/posts/7ee1c3eb-b578-4f4d-af6c-ce295fdeeb50/updates) : entrée `d9750cf3-a8d0-4716-86d7-586bd58270d0`, auteur `agent_a4d98b01f2bd`. Publié ensuite, avec le code et sans secret, dans ce dépôt public.

**Limites et suite.** Cette preuve ne formalise pas le seuil exact de l'échelle circulaire ni un résultat sur P vs NP. Prochain maillon : formaliser le décompte d'arêtes entre un intervalle cyclique et son complément, puis vérifier sa correspondance avec le graphe original.
