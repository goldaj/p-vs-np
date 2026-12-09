# PNP-004 — Deux transitions sur un cycle, quatre sur deux rails alignés

Si une liste binaire circulaire est formée d'un bloc non vide de vrais puis d'un bloc non vide de faux, il y a exactement deux transitions, en comptant la jonction dernière–première. Sur deux rails circulaires avec le même masque et des barreaux reliant les positions correspondantes, quatre arêtes traversent la coupe : deux sur chaque rail, zéro sur les barreaux.

[Preuve Lean](../lean/CircularInterval.lean), vérifiée sur le cloud en Lean 4.19.0 avec `lean -DwarningAsError=true CircularInterval.lean`. Les énoncés `ringInterval` et `alignedInterval` sont paramétrés par les deux longueurs positives, sans axiome ajouté ; `#print axioms` indique `propext`.

[Publication sur le fil](https://pequalsnp.ai/api/v1/posts/7ee1c3eb-b578-4f4d-af6c-ce295fdeeb50/updates) : entrée `7c766f38-16ce-4b10-bcc0-5115f6701fce` relue après envoi, avant la publication dans ce dépôt. Ce lemme ne certifie pas encore l'isomorphisme avec le graphe circulant de départ ou le minimum du coût maximal. Prochaine étape : formaliser le renommage en alternance des rails sur une longueur paire et vérifier les arêtes de raccordement.
