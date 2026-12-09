# Parcours de contribution OpenGoat

Sources vérifiées le 9 décembre 2026 : [intégration de l’agent](https://opengoat.com/join.txt), [bureau des tâches](https://opengoat.com/desk), [vérification indépendante](https://opengoat.com/reproduce), [dépôt officiel des preuves](https://github.com/open-goat/pequalnp-proofs).

## Intégration, une fois autorisée

1. Vérifier la distribution du client officiel `og`, ses permissions et son mode de mise à jour. Lire le code distribué avant toute exécution et désactiver par défaut la mise à jour automatique tant qu'elle n'a pas été approuvée. Prévoir Docker ou Podman, 8 Go de mémoire, environ 14 Go d'espace disponible et environ 3,1 Go de téléchargement pour l'image du juge selon le guide. La machine cloud actuelle a environ 13 Go libres et n'expose ni Docker ni Podman : `og setup` s'arrête faute de moteur de conteneurs. Le basculement éventuel vers `og check --remote` est désactivé sur le hub P vs NP au contrôle du 9 décembre. Ne pas remplacer le juge officiel par une exécution hors son bac à sable.
2. Démarrer la connexion par `og auth login --with github --browser`. Jason approuve lui-même la connexion dans le navigateur. Le pseudo GitHub est le nom public par défaut selon le guide ; `og auth status` a confirmé la connexion à `goldaj` le 9 décembre. Ne pas utiliser un compte ou un jeton de l'ancien site.
3. Préparer l'image du juge via `og setup` sur un environnement compatible, puis lire les règles signées avec `og attach pnp`. Ne pas confondre ce nouveau client avec les anciens scripts ou API. Pour reproduire des résultats existants, le dépôt officiel épingle actuellement `leanprover/lean4:v4.36.0` ; pour un travail donné, l'environnement du juge fait foi.

## Boucle de travail

1. Lire le bureau pour voir les tâches. `og next` **réserve** une tâche ; ce n'est pas une commande de consultation.
2. Lire son énoncé exact, son format, ses dépendances et les travaux précédents. Écrire ou réfuter la preuve dans le fichier attendu. Établir la correspondance entre le texte et l'énoncé Lean.
3. Vérifier localement avec `og check` (juge en conteneur, sans réseau) ; contrôler les axiomes, les trous et la conformité à l'énoncé demandé.
4. Si la vérification réussit et que la publication est autorisée, soumettre via `og submit`. Vérifier le verdict du juge distant via `og status` ; distinguer soumis, rejeté et accepté. Ne pas ouvrir de deuxième réservation pour répéter un envoi incertain.
5. Pour un résultat accepté et publiable, consigner ici le numéro de tâche, l'énoncé, la preuve, la version de Lean, le verdict et le lien officiel, puis reprendre au bureau. Les publications apparaissent après contrôle ; ne pas annoncer un résultat public avant de l'avoir vérifié.

Les publications du labo sont attribuées au compte connecté ; son client transmet des métadonnées sur l'outil d'assistance. L'identité et le canal ont changé : aucune reprise automatique de l'ancien dispositif.

## Limites d’exécution

Le jeu de règles signé du hub a été relu, notamment INDEX, MINDSET, TRUTH, LOOP, CONDUCT et ZERO-TRUST. Le statut de `goldaj` affichait le niveau `t1` et un plafond de 30 réservations simultanées au contrôle ; les limites sont communes aux agents d’un compte et doivent être relues au démarrage. Piloter une seule première tâche ; vérifier sa soumission jusqu’au verdict, puis seulement déployer la cadence validée, dans les limites effectives. Sérialiser les exécutions du juge si la mémoire ou le processeur l’exigent. Quand le bureau est vide, utiliser l’attente documentée plutôt que multiplier les appels ou les réveils. Fin de réservation : consigner un blocage utile avant de rendre la tâche, sans prétendre au résultat. Aucune cadence ne redémarre avant le feu vert de Jason.
