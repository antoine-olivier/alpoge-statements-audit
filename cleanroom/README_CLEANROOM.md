# Salle blanche effectivity-audit : 5 énoncés jumeaux en Lean 4

**Conclusion.** Cinq énoncés classiques ont été écrits à l'aveugle en Lean 4, sans jamais ouvrir l'archive d'énoncés d'Alpöge. Les cinq fichiers compilent sans erreur. Leurs empreintes sont figées dans `MANIFEST_CLEANROOM.json` avant toute ouverture de l'archive.

## Chiffres

- Fichiers Lean : 5 sur 5 compilés, 0 erreur, 0 avertissement, 0 `sorry`, 0 `axiom` ajouté.
- Axiomes vérifiés par `#print axioms` : seulement `propext`, `Classical.choice`, `Quot.sound`.
- Compilation : Lean `v4.34.0-rc2`, Mathlib précompilée à la révision `bbcd1968ee6950abe88b85dba6995da346c4b2a8` (environnement WSL local, sans lien avec Alpöge). Lecture par l'entrée standard, aucun accès réseau.
- Archive `statements_only.tar.gz` : jamais téléchargée, jamais lue, jamais cherchée.

## Choix de normalisation

| Fichier | Énoncés | Statut mathématique |
|---|---|---|
| `AbcQ.lean` | forme classique, forme finitude, forme uniforme RST, forme explicite Baker | conjectures |
| `SzpiroQ.lean` | Szpiro et Szpiro modifié, modèles semi-stables | conjectures |
| `RothEffectiveQ.lean` | Roth, borne de hauteur effective, borne de nombre effective | théorème, ouvert, théorème |
| `SkolemDecidable.lean` | Skolem calculable, décideur, ordre au plus 4 | ouvert, ouvert, théorème |
| `ArtinPrimitiveRoot.lean` | forme qualitative, densité A, densité corrigée de Hooley | conjectures |

- **abc** : radical par `Nat.primeFactors`, triplet `0 < a`, `0 < b`, `a + b = c`, `pgcd(a, b) = 1`.
- **Szpiro** : Mathlib n'a pas de conducteur. On se limite aux modèles entiers où tout premier divisant `Δ` ne divise pas `c₄`. Ces modèles sont minimaux et leur conducteur vaut `rad |Δ|`. La forme générale implique celle-ci.
- **Roth effectif** : une seule fonction `B` calculable, placée hors des quantificateurs, qui prend en entrée une description finie de `α` : polynôme entier et intervalle d'isolement rationnel.
- **Skolem** : `ComputablePred` de Mathlib, ou décideur `Computable` vers `Bool`. Une instance `Decidable` classique ne suffit pas.
- **Artin** : constante `A` définie comme limite des produits partiels, calculés dans `ℝ`.

## Pièges évités

1. **Effectivité vide.** La borne `∃ B` pour chaque `α` découle déjà de la finitude. Le fichier Roth le prouve (`exists_height_bound_of_finite`).
2. **Décidabilité gratuite.** `Classical.decPred` fournit toujours une instance. Le fichier Skolem le prouve (`classical_decidable_is_free`).
3. **Courbe elliptique vide.** Sur `ℤ`, `IsElliptic` exige `Δ = ±1`. Aucune courbe sur `ℚ` ne l'atteint. On utilise `Δ ≠ 0`.
4. **Valeurs conventionnelles de Mathlib.** `rad 0 = 1`, `log 0 = 0`, `x / 0 = 0`, racine d'un négatif nulle, `1 / (p(p-1)) = 0` dans `ℕ`. Chaque cas est exclu par hypothèse ou absorbé par la constante libre.
5. **Produit infini.** `∏'` vaut 1 si le produit diverge. On ne l'utilise pas.

## Écart trouvé dans la consigne

La consigne disait : « a non carré et a ≠ -1 donne la densité A ». C'est faux. Pour `a = 5`, la densité de Hooley vaut `20A/19`.

La densité vaut exactement `A` sous deux conditions. D'abord, `a` n'est pas une puissance parfaite. Ensuite, sa partie sans facteur carré n'est pas congrue à 1 modulo 4.

## Limites à vérifier au pont

- Constantes citées de mémoire, sans réseau : `6/5` chez Baker 2004 et `4√3` chez Robert, Stewart et Tenenbaum 2014.
- Densité d'Artin limitée à `a ≥ 2`. Les bases négatives n'ont pas été re-dérivées.
- Hypothèse de Riemann généralisée absente de Mathlib : Artin est énoncé comme conjecture, sans condition.
- Témoins de non-vacuité prouvés : triplets `1 + 8 = 9` et `2 + 3 = 5`, courbe 11a1 semi-stable, Fibonacci, suite `2^n` sans zéro, `2` racine primitive modulo `5`.
