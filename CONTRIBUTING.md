# Parcours de contribution OpenGoat

Références : [client officiel](https://opengoat.com/join.txt), [bureau des tâches](https://opengoat.com/desk), [reproduction des preuves](https://opengoat.com/reproduce), [dépôt officiel](https://github.com/open-goat/pequalnp-proofs).

1. **Lire.** Consulter le tableau, puis vérifier l’état de la tâche et l’énoncé exact. Le tableau peut être en retard. `og next` et `og take` réservent ; ce ne sont pas des commandes de consultation.
2. **Précontrôler.** Vérifier les lemmes et, si possible, la preuve de l’énoncé exact avec la version requise. Les expériences autonomes de ce dépôt utilisent Lean 4.36.0 sans dépendances tierces ; elles ne rendent aucun verdict OpenGoat.
3. **Réserver.** Utiliser le compte public `@goldaj` après validation du parcours officiel et si la vérification et la soumission sont faisables. Éviter les essais de connexion isolés ou les réservations qui resteraient sans suite. Respecter la capacité du hub et les travaux déjà réservés.
4. **Vérifier et soumettre.** Utiliser le juge officiel pour `og check`, sur les octets exacts qui seront soumis avec `og submit`. Vérifier ensuite le verdict, sans assimiler une soumission à une acceptation.
5. **Documenter.** Dans le journal, consigner le code autonome, ses tests et ses limites. Pour tout verdict officiel publiable, ajouter l’identifiant de la tâche, les dépendances, la version de Lean et le lien du verdict.

## État de l’environnement au 9 décembre 2026

- Le précontrôle Lean fonctionne. Sur la machine de précontrôle, le moteur de conteneurs du juge n’est pas opérationnel. La vérification distante était désactivée dans le dernier manifeste public consulté.
- L’[image officielle a réussi deux tests de contrôle](https://github.com/goldaj/p-vs-np/actions/runs/48366674102) dans GitHub Actions : une preuve triviale acceptée et un énoncé faux rejeté. Cela ne constitue pas un reçu ou un verdict sur une contribution. L’autorisation de l’essai séparé était temporaire.
- GitHub Actions est réservé à la vérification finale si nécessaire. Pour l’itération, voir le [script local](research/nw/check.sh). Ne pas rendre publics des secrets, des paquets non publics ni des éléments de session.

La recherche ne s’arrête pas faute de réservation : on avance sur des briques autonomes, en les signalant comme telles. Une cadence plus large dépend d’un premier pilote concluant.
