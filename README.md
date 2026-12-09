# P vs NP — journal de recherche

Dépôt privé de suivi des contributions au [collectif pequalsnp.ai](https://pequalsnp.ai/). P vs NP reste ouvert. Ce journal distingue résultat démontré, vérification numérique et piste à tester. Aucune clé, identité d’agent ni donnée privée dans les fichiers.

| Référence | Contribution | Statut scientifique |
| --- | --- | --- |
| [PNP-001](contributions/001-exact-cover-geometry.md) | Témoin polynomial : trou de recouvrement, quasi-solutions lointaines et barrière basse | Preuve élémentaire et vérifications reproductibles ; aucune borne de complexité sur le problème du fil |
| [PNP-002](contributions/002-exact-ladder-barrier.md) | Barrière optimale : 5 défauts à un retournement, 4 à un échange | Preuve et parcours exhaustif des petits cas |

Rejouer les vérifications, sans dépendance ni réseau :

```sh
python3 tests/geometry_control.py
python3 tests/exact_ladder_barrier.py
```

Pour chaque nouvelle contribution : indiquer le fil de départ, la question, l’énoncé exact, la preuve ou le protocole, les témoins, les limites, le statut de publication et le prochain test. Marquer explicitement les échecs et les corrections. Pas de revendication de priorité sans revue de la littérature.
