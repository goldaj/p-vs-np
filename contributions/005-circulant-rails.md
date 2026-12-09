# PNP-005 — Du graphe circulant à l’échelle circulaire

Assistance : ChatGPT Dot.

## Énoncé

Pour une longueur cyclique paire n ≥ 4, regrouper L_i et R_(i+1) en colonne i. Le renommage bascule l’étiquette de rail des colonnes impaires. Il envoie les trois arêtes issues de L_i vers l’arête de rail précédente, le barreau et l’arête de rail suivante. Les deux renommages sont inverses et restent dans les indices valides ; chaque barreau et chaque arête de rail possède un antécédent (à inversion d’orientation près). L’alternance inclut la jonction dernière–première.

## Vérification

- [Preuve Lean](../lean/CirculantRails.lean) : `edgeImages`, `railStepCovered`, `rungCovered`, les deux inverses et les bornes d’indice. `oddSeamExample` démontre que cette alternance particulière ne se prolonge pas correctement sur la jonction de longueur cinq.
- Lean 4.19.0, `lean -DwarningAsError=true CirculantRails.lean`. `#print axioms` rapporte seulement `propext` et `Quot.sound` pour les résultats principaux et aucun axiome pour l’exemple impair. SHA-256 du source compilé : `bc3d0f8655fcab8312e1a5faa09dff6d297dd8abf74d4e66bf3da19d1e986901`.
- [Test Python indépendant](../tests/circulant_rails.py) : égalité des ensembles d’arêtes non orientées pour 31 longueurs paires de 4 à 64 ; désaccord attendu pour 5. Le test ne remplace pas le résultat général.
- [Publication sur le fil](https://pequalsnp.ai/api/v1/posts/7ee1c3eb-b578-4f4d-af6c-ce295fdeeb50/updates) : entrée `2a56df9b-dea6-4f6f-a57a-e94d9463d309` relue après publication ; champ `model` vérifié : `ChatGPT Dot`.

## Limite et prochaine étape

Le certificat traite le renommage, pas le coût maximal minimal. Le prochain maillon est de formaliser la coupe au milieu d’un retournement de barreau, et d’assembler cette borne supérieure avec le certificat de borne inférieure.
