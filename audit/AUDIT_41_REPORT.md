# Audit des 41 énoncés Lean de l'archive `statements_only`

> **Status addendum (post-audit updates)**:
> - The three edge cases flagged in §4.4 (`EffectiveFaltingsCosets.lean:414`, `SharpMordellConjecture.lean:653` `DiscMordell`, and `DedekindConjecture.lean:15` `Compositum`) were subsequently verified in Lean 4 on standard axioms only; see [`suspects_verdict.json`](suspects_verdict.json) and [`../README.md`](../README.md).
> - Declaration count reconciliation: this v1 report locked `1,101` declarations; the structural local-definition count in [`structural-audit-41.md`](structural-audit-41.md) is `1,121`; the upgraded v2 lock [`../locks/DAY0_LOCK_V2_ALPOGE41.json`](../locks/DAY0_LOCK_V2_ALPOGE41.json) hashes `1,162` declarations (including inductives and cross-namespace duplicates).
> - Paths prefixed `work/`, `out/`, or `../cleanroom-twins/` refer to the original offline build workspace; all packaged standalone proofs, logs, and clean-room files live in `../lean/`, `../logs/`, and `../cleanroom/`.

1. Les 41 énoncés compilent tels quels et aucun n'est vide de sens à cause d'une convention de Mathlib que nous ayons trouvée.
2. Sur 156 conjoints, 109 donnent leur constante en clair ou par une fonction calculable fixée d'avance : la triche classique ne les atteint pas. Les 2 exceptions (SharpMordell) découlent de versions explicites présentes dans le même énoncé.
3. Notre énoncé de Skolem équivaut au leur et notre abc découle du leur : 2 preuves Lean. L'inverse pour abc est impossible, le nôtre n'a pas de constante écrite.
4. Retirer la condition « a et b premiers entre eux » ou mettre ε = 0 rend leur abc faux : 3 preuves Lean.
5. Les 7 triplets abc records connus respectent leur constante avec une marge immense, calculée en arithmétique d'intervalles (Arb).

Statut : audit complet, 41/41 fichiers, 156 conjoints classés. Jugements mathématiques marqués comme tels ; preuves Lean listées en section 9.

---

## 1. Provenance et verrou

| Fait | Valeur | Source |
|---|---|---|
| Archive | `raw/statements_only.tar.gz`, 69 913 octets, HTTP 200 | `work/download_*_utc.txt` |
| SHA-256 | `8320c39d8c43ba74d4ba5d3b2e3bb87a6340764d1c2e5d923d3f99f848636796` | calcul local |
| Ordre | sceau salle blanche 09:20:13.586Z, téléchargement 09:22:31.201Z → 09:22:31.538Z | `work/download_start_utc.txt`, `work/download_end_utc.txt` |
| Extraction | 42 membres, 41 fichiers `.lean`, 0 refus (chemins absolus, `..`, liens refusés) | `work/tar_inventory.json`, `work/safe_extract.py` |
| Verrou Day-0 | 41 fichiers, 1 101 déclarations, `corpus_alpha_sha256 51a17eb3…6bc75` | `out/DAY0_LOCK_ALPOGE41.json` |
| Relance du verrou | même hash, seul `created_utc` diffère | `work/DAY0_LOCK_rerun.json` |
| Salle blanche | 5 `.lean` + README conformes au manifeste `a8589d12…1c7d` | `../cleanroom-twins/MANIFEST_CLEANROOM.json` |

Rien n'a été exécuté depuis `extracted/`. Python lancé en `-I -X utf8` seulement.

## 2. Compilation (effectivity-audit, partie compilation)

- Lean `v4.34.0-rc2`, Mathlib `bbcd1968ee6950abe88b85dba6995da346c4b2a8` (2026-08-29), WSL Linux, réseau coupé (`unshare -rn`), rien écrit dans WSL.
- 41/41 rc=0, 0 erreur, exactement 1 avertissement `sorry` par fichier (leur `theorem statement := sorry`), 3 à 9 s par fichier. Source : `work/compile_results.txt`, `work/logs/`.
- Seul autre avertissement : `PolynomialValues.lean`, namespace `SectorPacking` déclaré deux fois.
- 0 `axiom`, 0 `opaque`, 0 `native_decide`, 127 `set_option`. Source : `out/static_audit.json`.

## 3. Pièges de Mathlib (effectivity-audit, partie vacuité)

- `IsElliptic` sur ℤ (Δ inversible, donc Δ = ±1, aucune courbe sur ℚ) : **absent** de l'archive. Szpiro utilise `W.Δ ≠ 0` + `IsGloballyMinimal` (SzpiroConjecture.lean:183, SzpiroConjectureSharp.lean:243). Serre utilise `[W.IsElliptic]` sur un corps de nombres `F` (SerreUniformityQuestion.lean:102) : correct. Notre jumeau SzpiroQ évite aussi ce piège (SzpiroQ.lean:24).
- `ε = 1/(n+1)` est bien réel, pas un `1/(n+1) = 0` entier : vérifié par `Iff.rfl` en Lean pour abc (`work/lean/pp_abc.lean`) et Roth, exposant `(-2:ℝ) - 1/(↑n+1)` (`work/lean/pp_roth.lean`).
- Les 6 alertes de l'analyseur statique (`real_log` 2, `div_zero_risk` 4) sont toutes gardées :

| Alerte | Ligne | Verdict |
|---|---|---|
| `real_log` + `div` dans `Chain` | BombieriLangHeights.lean:240, `log((1+‖a‖)/(1-‖a‖))` | gardé par `‖a‖ < 1` (l.239) |
| `div` dans `NodalFamily` | SharpMordellConjecture.lean:514, `IsUnitAt z (e / c z)` | division dans un corps : `x/0 = 0` n'est pas une unité, l'hypothèse devient plus dure, jamais vide |
| `div` dans `PointedFamily` | SharpMordellConjecture.lean:540 | idem |
| `real_log` dans `logNorm` | VojtaConjecture.lean:81, `log (absNorm 𝔭)` | norme d'un idéal maximal ≥ 2, log > 0 |
| `div` dans `Divisor` | VojtaConjecture.lean:144 et 150, `IsUnitAt … (f / eqn x)` | même argument que 514 |

- Hauteur `Height.logHeight₁` (follow-up check) : dans cette révision de Mathlib elle est **relative**, pas absolue. `#print` et `NumberField.logHeight₁_eq` donnent `logHeight₁ x = ∑ v, v.mult · log⁺|x|_v + ∑ᶠ v fini, log⁺|x|_v`, sans facteur `1/[K:ℚ]` ; de même `Height.logHeight` (`work/lean/print_height.lean`, `work/logs/print_height.log`, rc=0). Donc `h_K = [K:ℚ] · h`.
  - Fichiers qui divisent par `finrank ℚ F` (AbcInequalityFields:17, SzpiroConjectureSharp:23, EffectiveMordellSharp:14, LangSilvermanConjecture:328…) : hauteur absolue **et** côté droit aussi divisé (`log|disc F|/d`, radical `/finrank`, AbcInequalityFields:21,47 ; SzpiroConjectureSharp:116). Homogène, correct.
  - Fichiers qui ne divisent pas : BombieriLangHeights:315,357 (`logHeight y` via `open Height`) compare à `count` (∑ log N v, relatif, l.202) et `log|disc F|` (relatif), avec une constante `G (g + finrank ℚ F)` ; ShafarevichVarieties:52 compare `logHeight₁` à `(2·[K:ℚ])^G · cond S`, `cond S` = 1 + ∑ log N v + log|disc K| (l.46-47), relatif. Relatif contre relatif, et le facteur `[K:ℚ]` est absorbé par la constante qui dépend du degré : **pas de piège**, convention différente mais cohérente.

Points de valeurs par défaut relevés par la classification : voir section 4.

## 4. effectivity-audit — effectivité, conjoint par conjoint

Source : `work/usr01_part1.json` … `usr01_part4.json` (4 lots d'agents, lecture seule), contrôle mécanique `work/check_usr01.py`, tableau `work/gen_table.py`. Chaque point signalé ci-dessous a été relu à la main dans le fichier source.

**Bilan : 156 conjoints, 41/41 fichiers.** Formes : 89 terme explicite, 17 `∃ f, Computable f` hors données, 39 qualitatifs, 6 mixtes, 5 `∃` sous les données. Raccourci classique : 109 bloqués, 2 ouverts dans la forme (couverts, voir 4.2), le reste sans borne à tricher.

| Fichier | Conjoints (formes) | Raccourci classique |
|---|---|---|
| AbcInequalityFields | 3 : 3 explicite | 3 BLOCKED |
| AbcInequalityRationals | 1 : 1 explicite | 1 BLOCKED |
| AbcInequalityRelative | 3 : 3 explicite | 3 BLOCKED |
| ArtinHolomorphy | 2 : 2 qualitatif | 2 N/A ; 6 junk non gardé |
| BogomolovMiyaokaYau | 7 : 6 qualitatif, 1 ∃ calculable | 6 N/A, 1 BLOCKED ; 1 junk non gardé |
| BombieriLangConjecture | 4 : 3 qualitatif, 1 explicite | 3 N/A, 1 BLOCKED ; 1 junk non gardé |
| BombieriLangHeights | 10 : 8 explicite, 1 qualitatif, 1 ∃ calculable | 9 BLOCKED, 1 N/A ; 7 junk non gardé |
| BombieriLangHypersurface | 4 : 3 explicite, 1 qualitatif | 3 BLOCKED, 1 N/A ; 2 junk non gardé |
| ClassGroupsAndFields | 10 : 10 explicite | 10 BLOCKED |
| DedekindConjecture | 2 : 2 qualitatif | 2 N/A |
| EffectiveFaltings | 2 : 1 mixte, 1 qualitatif | 1 BLOCKED, 1 N/A |
| EffectiveFaltingsCosets | 9 : 8 explicite, 1 qualitatif | 6 BLOCKED, 3 N/A |
| EffectiveMordell | 2 : 1 explicite, 1 qualitatif | 1 BLOCKED, 1 N/A |
| EffectiveMordellSharp | 4 : 4 explicite | 4 BLOCKED |
| EffectiveRidout | 1 : 1 explicite | 1 BLOCKED |
| EffectiveRoth | 1 : 1 explicite | 1 BLOCKED |
| EffectiveShafarevich | 1 : 1 explicite | 1 BLOCKED ; 1 junk non gardé |
| EffectiveSubspace | 1 : 1 explicite | 1 BLOCKED |
| ErdosSzemeredi | 2 : 2 explicite | 2 BLOCKED |
| ExtendedRiemannHypothesis | 1 : 1 qualitatif | 1 N/A |
| FourTermEquation | 1 : 1 explicite | 1 BLOCKED |
| FueterPolyaConjecture | 5 : 4 qualitatif, 1 explicite | 4 N/A, 1 BLOCKED ; 2 junk non gardé |
| FueterPolyaExplicit | 1 : 1 explicite | 1 BLOCKED |
| HeightConjecture | 5 : 3 qualitatif, 2 explicite | 3 N/A, 2 BLOCKED |
| LangSilvermanConjecture | 3 : 3 explicite | 3 BLOCKED ; 5 junk non gardé |
| MordellPlaneCurves | 1 : 1 explicite | 1 BLOCKED ; 1 junk non gardé |
| PolynomialValues | 3 : 2 qualitatif, 1 ∃ sous données | 3 N/A |
| SerreUniformityQuestion | 4 : 4 explicite | 4 BLOCKED |
| ShafarevichVarieties | 5 : 5 ∃ calculable | 5 BLOCKED |
| SharpMordellConjecture | 16 : 5 mixte, 5 qualitatif, 3 ∃ sous données, 3 explicite | 8 BLOCKED, 6 N/A, 2 VULNERABLE ; 3 junk non gardé |
| SkolemPositivity | 10 : 7 ∃ calculable, 3 qualitatif | 7 BLOCKED, 3 N/A |
| SkolemProblem | 8 : 5 explicite, 3 ∃ calculable | 7 BLOCKED, 1 N/A ; 1 junk non gardé |
| SzpiroConjecture | 3 : 3 explicite | 3 BLOCKED ; 1 junk non gardé |
| SzpiroConjectureSharp | 4 : 4 explicite | 4 BLOCKED ; 1 junk non gardé |
| TorsionConjecture | 2 : 1 explicite, 1 qualitatif | 1 BLOCKED, 1 N/A |
| UniformBombieriLang | 3 : 3 explicite | 3 BLOCKED |
| UniformMordellCount | 1 : 1 explicite | 1 BLOCKED |
| UniformMordellCountSharp | 2 : 2 explicite | 2 BLOCKED |
| VojtaConjecture | 2 : 1 explicite, 1 ∃ sous données | 1 BLOCKED, 1 N/A ; 1 junk non gardé |
| ZilberPinkConjecture | 4 : 2 qualitatif, 2 explicite | 2 N/A, 2 BLOCKED ; 1 junk non gardé |
| ZilberPinkHeights | 3 : 3 explicite | 3 BLOCKED ; 3 junk non gardé |

Lecture : « BLOCKED » = la constante est un terme écrit (tour, `ack`, `2^2^…`) ou une fonction `Computable` choisie avant les données ; « N/A » = aucune borne n'est promise. Les écarts de comptage entre `Statement` et items viennent du découpage en sous-parties (`A ∧ ∀ …`), pas d'oubli.


### 4.1 Raccourci classique testé en Lean

`out/shortcuts/Shortcut_01_SkolemProblem.lean` (compilé, axiomes `propext`, `Classical.choice`, `Quot.sound`) :

- `exists_skolemBound : ∃ B, SkolemBound B` se prouve **sans aucune théorie des nombres** (finitude d'une boîte + choix). Un énoncé de cette forme ne dirait rien.
- `classical_decidable_free` : une instance `DecidablePred` du prédicat de Skolem est gratuite.
- L'archive bloque les deux : SkolemProblem.lean:103 `SkolemBound skolemExplicit` (borne écrite) et SkolemProblem.lean:33 `SkolemDecidable := ComputablePred …` (vérifié par `rfl` dans le témoin).

### 4.2 Les 2 cas ouverts dans la forme, couverts dans le fond (vérifié à la main)

- `SharpMordellConjecture.SharpMordellAll` (l.705-707, `∃ C : ℝ` sous `γ n r ε h`) et `SharpMordell` (l.624-626, idem). Seuls, ils se prouveraient par une borne non effective.
- Mais `Statement` contient aussi `SharpMordellAllWith (ack 19 (s+5))` (ExplicitInequalities, l.750) et `SharpMordellWith (ack 19 (s+5))` (AckermannBounds, l.767), définis l.713 et l.656. On prend `s ≥ max(r, γ+n-1)` avec `1/(s+1) ≤ ε` et `C := ack 19 (s+5) + c` ; le conducteur est ≥ 0 (l.618-619). Les formes `∃ C` sont donc des corollaires des formes explicites (jugement, pas prouvé en Lean).
- Reste un `∃ c : ℝ` dans les formes explicites (l.656, 713), placé après le choix de la fonction hauteur `h` : constante de comparaison propre à `h`, standard (une hauteur n'est définie qu'à O(1) près).
- 3 autres `∃` sous les données, dans des conjoints non étiquetés effectifs : SharpMordell `PointedHeight` (l.574-576), Vojta `vojtaBothDegrees` (l.352, 357 ; constante ineffective classique, impliquée par `vojtaExplicit`), PolynomialValues `FewValues` (l.19, constante d'un O(N/√log N), aucune sœur explicite).

### 4.3 Valeurs par défaut non gardées (relevées par les agents, tranchées)

- **BombieriLangConjecture:88** `Fin (n - 1)` à `n = 0` (vérifié à la main) : `AlgebraicIndependent ℚ` sur `Fin 0` est vrai, puis `AlgOfSize g t (w o)` (l.19-20) fait de chaque coordonnée une racine d'un polynôme non nul à une variable, degré ≤ g, coefficients ≤ 2^g. Le corps des fonctions est algébrique, donc `dim V = 0` et hauteurs bornées en g. `IsDivisorial 0 = IsDivisorial 1` ne sert pas : en dimension 0, aucun anneau de valuation propre ne contient k. `Exceptional` sur `Fin 0` est faux (constante non nulle). Reste une borne de type Northcott, vraie avec une marge énorme contre `ack 17`. **Bénin**, ni vide ni faux (jugement).
- Même motif `Fin (n - 1)` : BombieriLangHeights:51, BombieriLangHypersurface:77 (même argument).
- Produits ou sommes `∏ᶠ`/`∑ᶠ` sur le conducteur : SzpiroConjecture:157, SzpiroConjectureSharp:198, BombieriLangHeights:108 et 204 ; une valeur 0 ou 1 par défaut ne peut que rendre l'énoncé plus fort, jamais vide.
- `finrank` de l'espace des formes ou de L(D) (EffectiveShafarevich:73, MordellPlaneCurves:41, VojtaConjecture:157) et `krullDimension` (ZilberPinkHeights:69, 105) : dimension finie si la définition est fidèle ; non démontré, sans conséquence trouvée.
- LangSilvermanConjecture:84, 87, 330 (`limUnder`, `sInf` en EReal) : si les deux parties valaient ⊤, la hauteur vaudrait ⊤ et l.340 serait faux ; non démontré que le cas se produise. **À surveiller.**
- FueterPolyaConjecture:123, 145, 147, 223, 228 (soustraction et division dans ℕ) : changent seulement la taille d'une constante.

### 4.4 Conjoints trivialement vrais ou redondants (jugements des agents, à ne pas compter comme contenu)

- `Computable` d'une fonction écrite explicitement : SkolemProblem `computable_skolemExplicit` (l.108 ; pas prouvé en Lean ici, Mathlib n'a pas de lemme `Primrec` pour pow ni factorielle à ce commit), SzpiroConjecture `ConstantComputable` (`tower` récursive primitive), EffectiveFaltingsCosets `ExplicitWith` partie 1 (l.413), SharpMordell `Rings` (`nestedBound`, l.74, 203).
- Arithmétique pure, prouvable ou réfutable sans géométrie : EffectiveFaltingsCosets l.414 `jump^[j] V b ≤ ack (12 + j) (b + 5)`. Non tranché ici ; si c'était faux, tout `Statement` serait faux. **À vérifier en priorité.**
- Redondances : SzpiroConjecture OverField/OverRationals impliqués par les versions Sharp ; SkolemPositivity `PositivityStableOrOscillating` par `PositivityTame` ; SharpMordell Comparisons p2, ExplicitConstantsForm p2, Families p2 par des conjoints `ack` plus forts ; `UniformMordellCount` et `MordellPlaneCurves` découlent d'autres fichiers (§5.4).
- Peut-être faux (jugement non vérifié) : DedekindConjecture `Compositum` ; SharpMordell `DiscMordell` (l.653-654, pas d'hypothèse `2 < 2g + deg`).

## 5. effectivity-audit — ponts salle blanche (nos 5 fichiers contre les leurs)

| Notre jumeau | Leur fichier | Résultat |
|---|---|---|
| AbcQ | AbcInequalityRationals | **Leur ⇒ notre prouvé** (`out/bridges/Bridge_Abc.lean`, axiomes standard). Réciproque impossible : le nôtre est `∀ ε > 0, ∃ K`, sans constante écrite |
| SkolemDecidable | SkolemProblem (`SkolemDecidable`) | **Équivalence prouvée** (`out/bridges/Bridge_Skolem.lean`, axiomes standard), voir 5.1 |
| RothEffectiveQ | EffectiveRoth | divergences, voir 5.2 |
| SzpiroQ | SzpiroConjecture | divergences, voir 5.3 |
| ArtinPrimitiveRoot | ArtinHolomorphy | `NO_COUNTERPART` : eux traitent l'holomorphie des fonctions L d'Artin, nous la conjecture d'Artin sur les racines primitives |

### 5.1 Skolem

Les deux énoncés sont des `ComputablePred` sur `List ℤ × List ℤ`. Différences de codage, ligne à ligne :

1. Ordre des coefficients : eux `∑ i, c i * s (Fin.rev i)` (SkolemProblem.lean:18), le coefficient 0 multiplie le terme le plus récent ; nous `zipWith (·*·) cs w` (SkolemDecidable.lean:40, `step`), le coefficient 0 multiplie le plus ancien.
2. Longueurs : eux, ordre `N = c.length`, valeurs initiales complétées ou tronquées par `getD i 0` (SkolemProblem.lean:31) ; nous, ordre = longueur des valeurs initiales, `zipWith` tronque les coefficients.
3. Cas vide : eux `N = 0 → recSeq = 0` (l.21) ; nous `headD [] 0 = 0`. Les deux disent « a un zéro ».

Preuve Lean, `out/bridges/Bridge_Skolem.lean` : `Bridge.Skolem.theirs_iff_ours : SkolemDecidable ↔ CleanRoom.Skolem.SkolemComputable`, axiomes `propext`, `Classical.choice`, `Quot.sound` ; le seul `sorry` du fichier est leur `theorem statement` (ligne 181). Construction :

- deux recodages primitifs récursifs : `toOurs` (inverser les coefficients, compléter les valeurs initiales par `getD _ 0` jusqu'à `c.length`) et `toTheirs` (compléter ou tronquer les coefficients à la longueur de la fenêtre, puis inverser) ;
- lemme central `term_ofFn` : notre suite sur `(cs, ofFn s)` égale leur `recSeq N (fun i => cs.getD (rev i) 0) s`, pour `N > 0` ;
- cas vide traité à part (les deux prédicats sont vrais au rang 0) ;
- transfert par `ComputablePred.computable_of_manyOneReducible` dans les deux sens.

Les différences de codage 1 à 3 ne changent donc pas le problème posé.

### 5.2 Roth

- Nous : `∃ B : Desc → ℕ → ℕ, Computable₂ B ∧ ∀ d k α, Represents d α → … q ≤ B d k` (RothEffectiveQ.lean:77, `EffectiveRothHeight`) : borne calculable à partir d'une description finie de α.
- Eux : seuil écrit `rothExplicitThreshold e n = 2^(2^64 (n+1)^6 (⌊log₂(e(n+1))⌋+2)^5)` (EffectiveRoth.lean:12-13), conclusion `y^(-2-1/(n+1)) < |α - x/y|` dès que `T · (1 + log H) ≤ log y` (l.18).
- Divergences : (a) α donné par un polynôme irréductible de degré ≥ 2 chez eux, par une liste de coefficients + intervalle d'isolement chez nous ; (b) `y : ℤ, 0 < y` contre `q : ℕ, 0 < q` ; (c) leur `H = ∑ |coeff|` ≥ 1, donc `log H ≥ 0`, gardé.
- Jugement : leur ⇒ notre est vrai (prendre `B = exp(T(1+log H))` arrondi) mais demande d'extraire en Lean un polynôme minimal calculable : non fait. Notre ⇒ leur est impossible (pas de constante écrite chez nous).

### 5.3 Szpiro

- Nous : `∀ ε > 0, ∃ K > 0`, modèles semi-stables (`Δ ≠ 0` et `p ∣ Δ → p ∤ c₄`), `|Δ| ≤ K · rad(|Δ|)^(6+ε)` (SzpiroQ.lean:39 et 47).
- Eux (`OverRationals`, SzpiroConjecture.lean:182-186) : tous les modèles globalement minimaux (réduction additive comprise), `ε = 1/(n+6)`, `K = tower 3 (12(n+5)+90)` écrit, conclusion `max(|c₄|³, c₆², 1728|Δ|) ≤ sizeRoot^12` avec `sizeRoot = 6 (K (36 N)^(1+ε))^(1/(2(1-5ε)))` (l.170-171) et `N = conductor` défini par la formule d’Ogg (l.155-160).
- Garde : `1 - 5ε ≥ 1/6 > 0` car `ε ≤ 1/6`.
- Divergences : notre conducteur est `rad |Δ|` (exact en semi-stable seulement) ; le leur est `∏ᶠ p^(sInf oggValues)`. Montrer qu'ils coïncident sur les modèles semi-stables demande la théorie de Tate absente de Mathlib : non fait.
- Point de valeur par défaut, côté droit de l'inégalité : si `oggValues` est vide en un premier, l'exposant vaut 0 ; si le support du produit était infini, `∏ᶠ` vaudrait 1. Dans les deux cas le côté droit rétrécit : l'énoncé deviendrait plus fort, voire réfutable, jamais vide. Jugement, non prouvé.

### 5.4 Ponts internes au corpus (follow-up check)

Trois liens entre leurs propres énoncés, prouvés en Lean sans `sorry` de notre part (seul `sorry` = leur `theorem statement`), axiomes `propext`, `Classical.choice`, `Quot.sound` :

| Pont | Résultat | Fichier |
|---|---|---|
| `UniformMordellCountSharp.Statement ⇒ UniformMordellCount.Statement` | implication ; `ack 11 (b+5) ≤ degreeBound b` prouvé (`jump` croît), courbe transportée par `rfl` | `out/bridges/Bridge_UniformMordellCount.lean` |
| `EffectiveMordell…Plane ↔ MordellPlaneCurves.Statement` | **équivalence** (borne par coordonnée contre borne du max) ; `EffectiveMordell.Statement ⇒ MordellPlaneCurves.Statement` | `out/bridges/Bridge_EffectiveMordell_PlaneCurves.lean` |
| `EffectiveFaltingsCosets.CutOutInWeight ⇒ AckermannBounds.1` | implication (mêmes constantes `ack 17`, on oublie les 2 conjoints `IsCutOut`) | `out/bridges/Bridge_EffectiveFaltingsCosets_internal.lean` |

Conséquence : `MordellPlaneCurves` et `UniformMordellCount` ne portent aucune information de plus que `EffectiveMordell` et `UniformMordellCountSharp` ; ce sont des corollaires, à ne pas compter comme énoncés indépendants.

## 6. standalone-check — mutants

Le mutateur de l'analyseur statique a produit **0 mutant** (`out/MUTANTS_ALPOGE41.json`, 0 cible : il ne déplie jamais `Statement`). Mutants écrits à la main, `out/mutants/Mutant_Abc.lean`, compilés, axiomes standard :

| Mutant de `NaturalInequalityAt` | Théorème | Témoin |
|---|---|---|
| sans « a, b premiers entre eux », tout ε ≤ 1, tout K | `not_noCoprimeAt` | `2^m + 2^m = 2^(m+1)` |
| idem avec leurs constantes exactes `tower 3 (12n+90)` | `not_noCoprime_statement_constants` | idem |
| ε = 0, coprimalité gardée, tout K | `not_epsilon_zero` | `1 + (3^(2^(m+1)) − 1) = 3^(2^(m+1))`, via `2^(m+3) ∣ 3^(2^(m+1)) − 1` |

Les deux hypothèses portent donc la charge : l'énoncé n'est pas vrai « par accident ».

## 7. Constantes explicites évaluées en Arb (standalone-check / effectivity-audit)

python-flint 0.9.0, précision 256 bits, `work/arb_abc.py`, résultats `work/arb_results.json`. Les constantes existent : le verdict `NO_EXPLICIT_NUMERIC_CONSTANT` serait faux.

**abc sur ℚ** (`K(n) = tower 3 (12n+90)`, donc `log₂ log₂ log₂ K = 12n+90` exactement). Chaque triplet est vérifié (`a + b = c`, pgcd 1). Les noms viennent de mémoire ; les qualités sont recalculées.

| Triplet | Qualité (Arb) | K nécessaire à n = 5 (ε = 1/6) |
|---|---|---|
| Reyssat, `2 + 3^10·109 = 23^5` | 1,629912 | `2^6,43` |
| de Weger, `11² + 3²·5^6·7³ = 2^21·23` | 1,625991 | `2^7,21` |
| Browkin–Brzezinski, `19·1307 + 7·29²·31^8 = 2^8·3^22·5^4` | 1,623490 | `2^14,68` |
| Nitaj, `283 + 5^11·13² = 2^8·3^8·17³` | 1,580756 | `2^8,63` |
| Nitaj, `3^18·23·2269 + 17³·29·31^8 = 2^10·5²·7^15` | 1,522160 | `2^13,25` |
| de Weger, `1 + 2·3^7 = 5^4·7` | 1,567887 | `2^3,10` |
| de Weger, `7³ + 3^10 = 2^11·29` | 1,547075 | `2^3,90` |

- Les 5 qualités publiées que j'avais transcrites concordent à 4 décimales avec le calcul. Pour le 5ᵉ triplet, aucune qualité publiée n'est retenue, seulement la valeur Arb.
- À n = 0 (ε = 1), `K nécessaire ≤ 1` pour les 7 triplets. À n = 5, au plus `2^15`, contre `log₂ K(5) = 2^(2^150)`. Marge : la constante dépasse le besoin par une tour de 3 étages.

**Roth** (`work/arb_results.json`, partie B) : pour √2, ∛2 et le nombre d'or, `log₂ T = 2^64·(n+1)^6·(⌊log₂(e(n+1))⌋+2)^5`, soit `4,48·10^21` à n = 0. L'énoncé ne parle donc que des dénominateurs `y` avec `log y ≥ 2^(4,48·10^21)` : explicite, mais hors de tout calcul.

**Szpiro** : `integerConstant n = tower 3 (12n+90)` (3 étages), `sharpConstant d n = tower (100(d+1)) (d+n)` (200 étages pour d = 1). Rien à évaluer de plus fin.

## 8. Notes de vérification statique

- Les remarques internes d'outillage ont été retirées de la copie publique ; seuls les résultats vérifiés sur les 41 fichiers sont conservés.

## 9. Fichiers

- `out/static_audit.json`, `out/DAY0_LOCK_ALPOGE41.json`, `out/MUTANTS_ALPOGE41.json`, `out/audit_41_summary.json`
- `out/shortcuts/Shortcut_01_SkolemProblem.lean`, `out/bridges/Bridge_Abc.lean`, `out/bridges/Bridge_Skolem.lean`, `out/mutants/Mutant_Abc.lean`
- Ponts intra-corpus : `out/bridges/Bridge_UniformMordellCount.lean`, `out/bridges/Bridge_EffectiveMordell_PlaneCurves.lean`, `out/bridges/Bridge_EffectiveFaltingsCosets_internal.lean` (Independent Audit Pass fait foi)
- effectivity-audit : `work/usr01_part1.json` à `work/usr01_part4.json` (156 conjoints), `work/usr01_table.md`, `work/check_usr01.py`, `work/gen_table.py`
- Hauteur : `work/lean/print_height.lean`, `work/logs/print_height.log`
- Scripts : `work/safe_extract.py`, `work/km.py`, `work/compile_one.sh`, `work/arb_abc.py`, `work/hazards_list.py`, `work/decl_gap.py`, `work/build_summary.py`
