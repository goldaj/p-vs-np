# Vérification formelle Lean

Version vérifiée sur l’environnement cloud : Lean 4.19.0 (commit 6caaee842e94), distribution Linux x86_64 officielle et dépendance seule `Std`. SHA-256 observé de l’archive : `6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe`.

```sh
cd lean
elan run leanprover/lean4:v4.19.0 lean -DwarningAsError=true FirstCrossing.lean
```

Deux exécutions locales réussies, sans `sorry`, `native_decide` ni axiome ajouté. Résultat de `#print axioms` :

```
'PvsNP.rungDifferencePositive' depends on axioms: [propext, Quot.sound]
'PvsNP.cutAtThree' depends on axioms: [propext, Quot.sound]
'PvsNP.visits' depends on axioms: [propext, Quot.sound]
```

Portée de [PNP-002](../contributions/002-exact-ladder-barrier.md) : franchissement obligatoire d’un entier intermédiaire par un chemin à pas d’augmentation ≤1, arithmétique des trois sommets sur deux rails. Les faits de géométrie des cycles restent des hypothèses des lemmes Lean ; cette vérification ne formalise ni tout le témoin ni une preuve de P vs NP.
