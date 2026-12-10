# Journal de recherche · Nisan–Wigderson / témoins faciles

**9 décembre 2026.** Les sources ci-dessous sont des précontrôles autonomes écrits avec ChatGPT Dot. Aucun fichier n’est un paquet de juge, une soumission en cours ou une preuve de P vs NP. Le point de départ est la brique **C3 à difficulté moyenne** décrite sur [OpenGoat](https://opengoat.com/pnp) ; elle ne se confond pas avec le problème parent qui suppose une difficulté dans le pire cas.

## Résultats reproductibles

| Brique | Résultat et limite |
| --- | --- |
| [Coordonnées de grille](lean/NWGridCore.lean), [paramètres](lean/NWQuadraticParams.lean) | Indexation injective de la grille, taille quadratique et nombre de sorties suffisant. Les bornes de paramètres utilisent l’hypothèse explicite d’un premier dans un intervalle donné ; le code autonome ne prouve pas l’existence de ce premier. |
| [Masques ordonnés](lean/NWOrderedGrid.lean) | Un seul bit par ligne, lu à l’indice physique attendu. Le nombre de bits communs entre deux masques est exactement le nombre de lignes où ils choisissent la même colonne. La borne algébrique sur ce nombre reste à relier au modèle. |
| [Catalogue de coefficients](lean/NWCoefficientCatalogue.lean) | Numérotation en base p sans doublons, évaluation modulaire par Horner avec valeurs intermédiaires inférieures à p², et transfert d’une borne sur les racines vers le comptage du recouvrement. Le raccord à la borne de racines sur un corps reste à formaliser. |
| [Résidus des lignes](lean/NWBoundedResidue.lean) | Pour au plus p lignes, la conversion en résidus modulo p est injective. Une borne sur des racines distinctes suffit donc à borner le recouvrement, sans compter plusieurs fois la même racine. |
| [Borne de recouvrement](lean/NWSyntheticRoot.lean) | Pour deux listes distinctes de k coefficients, les masques partagent au plus k−1 bits si les lignes sont distinctes modulo p et si le modulo vérifie la loi de simplification des produits. La preuve retire une racine à chaque division synthétique. Le module de grille à module premier déduit cette loi de la primalité. |
| [Grille à module premier](lean/NWPrimeGrid.lean) | Un premier satisfait la simplification requise, y compris pour les différences signées. Une recherche bornée trouve ce premier si l’intervalle en contient un. Lean vérifie ensuite le nombre de bits par masque, leur longueur exacte après remplissage et le recouvrement maximal de 2a pour les paramètres de C3. L’existence du premier dans l’intervalle reste une hypothèse explicite de cette version autonome. |
| [Générateur exécutable](lean/NWExecutable.lean) | Calcule la taille à partir de la graine, choisit le premier, forme les masques et lit la table bit par bit. Lean vérifie la longueur et la valeur de chaque bit sous l’hypothèse d’un premier dans l’intervalle. La longueur de sortie est bornée même sur entrée mal formée. Cela ne prouve ni le temps TM2 ni l’indiscernabilité du générateur complet. |
| [Tirages](lean/NWSeedSplit.lean), [recouvrement](lean/NWOverlap.lean), [bits ignorés](lean/NWPrefix.lean) | La scission d’une graine respecte l’ordre et les comptes exacts des mots binaires. Une fois le complément fixé, un autre masque ne lit que les coordonnées communes. Cela ne construit pas encore la famille algébrique de masques. |
| [Pas hybride](lean/NWHybridWords.lean), [comptage](lean/NWConditioning.lean), [prédicteur](lean/NWPredictionBit.lean) | Une différence de plus de 1/8 entre les deux distributions force un pas utile. Le prédicteur obtient un avantage strict supérieur à 1/q avec un seul complément, une seule polarité et une seule règle d’égalité pour toutes ses entrées. La preuve suppose les masques de la bonne arité. |
| [Circuits](lean/NWSharedCircuit.lean), [câblage](lean/WireRelocation.lean), [tables](lean/NWRestrictedLookup.lean) | Deux copies du distingueur partagent leurs tables. Le coût et l’usage de portes AND/OR/NOT à deux entrées au plus sont vérifiés dans un modèle autonome. Le modèle respecte la lecture par défaut `false` d’un indice inexistant ; il n’est pas encore relié par une preuve à la définition importée par le juge. |
| [Lecture binaire](lean/NWBinaryLookup.lean), [récupération de la taille](lean/NWRecoverParameter.lean) | Lecture à partir du bit de poids faible, sans adresse développée en unaire. L’étape de filtrage n’agrandit pas l’entrée empaquetée sous les propriétés d’encodage indiquées. Pour d > 0, la longueur d·m²+d détermine m sans lire la table. Pas encore de certificat TM2 de temps polynomial. |
| [Adresses et raccord à l’hybride](lean/NWAddressRoundtrip.lean) | Aller-retour entre mots binaires et indices, sans perte ni doublon pour les mots de longueur fixée. Pour le générateur réellement exécuté, un écart strict supérieur à 1/8 implique un prédicteur dont l’avantage dépasse 1/q, sous les hypothèses indiquées. Le prédicteur n’a pas encore de borne dans le modèle exact du juge. |
| [Câblage du préfixe hybride](lean/NWPivotWiring.lean) | Après fixation des autres bits de la graine et des bits aléatoires de fin, chaque sortie du préfixe lit exactement ses fils d’intersection, dans l’ordre. Le préfixe de i sorties est réalisé dans le modèle autonome avec au plus i·5·2^k portes, où k borne le recouvrement. Le même préfixe est réutilisé dans les deux appels. |
| [Deux appels au distingueur](lean/NWTwoArms.lean) | Un seul préfixe câblé, deux copies du distingueur, deux constantes partagées et deux portes de décision. Lean relie le circuit à la règle de prédiction et borne sa taille par i·5·2^k + 2·taille du distingueur + 4 dans le modèle autonome. L’étape suivante le relie au comptage exact dans le modèle autonome. |
| [Réduction au petit circuit](lean/NWConcretePivot.lean) | Pour le générateur réel et un distingueur du modèle autonome, un écart strictement supérieur à 1/8 force un circuit prédisant la table avec un avantage supérieur à 1/q et au plus L·5·2^(2a) + 2·taille du distingueur + 4 portes. Hypothèses : existence du premier dans l’intervalle, q ≥ 8L. Ni transport vers le juge ni certificat TM2 à ce stade. |
| [Indiscernabilité conditionnelle, comptages numériques](lean/NWNumericFooling.lean) | Si chaque petit circuit du modèle autonome prédit la table avec un avantage au plus 1/q, l’écart d’acceptation du distingueur entre générateur et hasard est au plus 1/8. Les deux comptages passent par les vraies énumérations numériques et sont ramenés au même dénominateur, sans arrondi. Le résultat suppose l’existence d’un premier dans la fenêtre et q ≥ 8L. |
| [Passerelle vers les portes nommées](lean/NWGateBridge.lean) | La conversion conserve tous les indices de fils, les valeurs, le nombre de portes et la limite de deux entrées par porte. La borne d’indiscernabilité passe à toute interface ayant les mêmes évaluateurs AND/OR/NOT. Les tables utilisent AND/OR sans entrée pour les constantes, comme dans la définition publique ; l’instanciation avec les imports exacts du juge reste à compiler. |
| [Choix du seuil avant le générateur](lean/NWQuantifierOrder.lean) | Pour un budget de distingueur m^b+b, Lean choisit q(m) positif et borné par un polynôme de degré max(2a,b). Ce choix dépend de a et b, pas de e ni de la table. Le même générateur convient ensuite à toutes les tailles m. Ce théorème autonome est conditionnel à la fenêtre de premiers ; il ne certifie pas le temps TM2. |
| [Recherche de premier à compteur borné](lean/NWUnaryPrime.lean) | Un compteur qui revient à zéro reproduit exactement le reste de chaque division. Remplacer la recherche d’origine ne change aucune sortie du générateur. Le nombre de mises à jour du compteur, même sans arrêt anticipé, est cubique en longueur de graine à paramètres fixés. Cette borne ne compte pas encore les mouvements de la machine TM2. |
| [Compteur représenté par deux piles](lean/NWUnaryStacks.lean) | Un reste de p modulo d > 0 est représenté par la longueur de la pile consommée. Lean borne les opérations abstraites de pile par 2p après initialisation, réinitialisations comprises. En comptant aussi l’initialisation, tous les restes de la recherche dans [0,2m] tiennent dans 3(2m+1)^3 opérations comptabilisées. Ce n’est pas encore un programme TM2. |
| [Générateur exécutant la recherche à piles](lean/NWStackPrime.lean) | La recherche à deux piles calcule le même test de divisibilité et choisit le même premier. Lean prouve l’égalité des sorties pour toute table et toute graine, même mal formées. La borne cubique porte sur la création du compteur et ses transferts, pas sur l’intégralité de la machine TM2. |
| [Existence du premier](mathlib/NWBertrand.lean) | Le théorème de Bertrand de Mathlib garantit la fenêtre pour tous les paramètres. La recherche à deux piles trouve donc toujours un premier sur une graine de taille valide ; la borne d’indiscernabilité ne prend plus cette existence comme hypothèse. |
| [Témoins](lean/HardWitnessCore.lean), [seuils MA](lean/MAPerturbation.lean) | Raisonnements conditionnels sur les exceptions finies et maintien des seuils de décision sous une perturbation de 1/8. Aucun résultat sur la séparation des classes. |

[BandColorCore](lean/BandColorCore.lean) et [WAMExactCountCore](lean/WAMExactCountCore.lean) sont des contrôles autonomes, pas des réponses déposées à une tâche. [NWHybridTelescoping](lean/NWHybridTelescoping.lean) établit le télescopage pour les deux signes de l’écart.

## Ce qui n’a pas fonctionné ou ne suffit pas

- Tester la commande d’installation et deux énoncés dans l’image officielle a validé le moteur du juge, pas une contribution. La session temporaire n’est pas une session permanente.
- Relocaliser les indices en ajoutant simplement un décalage est faux : un fil auparavant inexistant peut devenir valide. Le précontrôle réserve un fil faux vivant et redirige aussi un indice de sortie inexistant.
- Énumérer tous les sous-ensembles sur une graine de taille quadratique peut prendre un temps exponentiel dans la longueur de la table. La piste retenue énumère des graphes de polynômes de degré borné, avec contrôle du nombre de racines d’une différence non nulle.
- Une base composée ne remplace pas un corps : Lean vérifie que le polynôme de degré 1 **2X** a deux racines modulo 4. La preuve du recouvrement maximal doit donc conserver l’hypothèse algébrique.
- Même avec un premier, il faut au plus p lignes : sur quatre lignes modulo 3, Lean vérifie que **X** et zéro coïncident en 0 et en 3. Ce sont deux lignes, mais une seule racine du corps.
- Le sélecteur unaire du [module de recherche existant](https://github.com/open-goat/pequalnp-proofs/blob/main/lean/PEqualNP/Library/Universal/SStepCPT.lean) ne prend pas une adresse binaire brute. La construction a été remplacée par un filtre de parité qui parcourt effectivement la table.
- Le passage de la difficulté dans le pire cas à la difficulté moyenne est un chantier distinct. Une petite erreur annoncée dans un théorème d’amplification ne suffit pas : la taille du circuit reconstruit, les paramètres relatifs et leur ordre doivent aussi coïncider.

## Suite

1. Instancier la passerelle dans le modèle de circuits officiel et vérifier l’ordre des quantificateurs. Le module Mathlib a levé l’hypothèse d’existence du premier.
2. Relier la preuve de circuit aux définitions exactes d’OpenGoat et vérifier l’ordre des quantificateurs.
3. Certifier dans le modèle de machines TM2 l’algorithme complet : sélection du premier, projections, lecture et production des bits, avec un coût polynomial sur toutes les entrées.
4. Qualifier un énoncé autonome réellement adressable pour le premier pilote. Un contrôle local ou une note de ce dépôt ne remplace ni la réservation ni le verdict du juge.

Références : [Nisan–Wigderson, Hardness vs Randomness](https://www.sciencedirect.com/science/article/pii/S0022000005800431), [Sudan–Trevisan–Vadhan, Pseudorandom Generators without the XOR Lemma](https://eccc.weizmann.ac.il/eccc-reports/1998/TR98-074/index.html), [modèle de calcul public d’OpenGoat](https://github.com/open-goat/pequalnp-proofs/blob/main/lean/PEqualNP/Defs/Base.lean).

## Reproduire

Depuis la racine du dépôt, avec Lean 4.36.0 et Python 3, sans Mathlib ni Actions :

```bash
bash research/nw/check.sh
# Ou passer le chemin d’un binaire Lean 4.36.0 :
bash research/nw/check.sh /chemin/vers/lean
```

Le contrôle autonome recompile 34 modules. Pour vérifier le 35e avec [Mathlib épinglé](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842), depuis cette révision de Mathlib, sous Lean 4.36.0 :

```bash
lake exe cache get Mathlib.NumberTheory.Bertrand
NW_WITH_MATHLIB=1 lake env bash /chemin/vers/p-vs-np/research/nw/check.sh
```

Les deux modes ont été vérifiés séparément. Le [script de contrôle de grille](tools/nw_grid_audit.py) couvre 1 017 431 paires sur cinq cas finis ; ce n’est pas une preuve de sécurité. Les [sommes SHA-256](SHA256SUMS) identifient les sources et outils contrôlés.
