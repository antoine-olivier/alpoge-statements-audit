# Audit structurel indépendant — `statements_only.tar.gz` (41 fichiers Lean 4)

> **Status addendum**: `HeightNormalization.lean` is now compiled in [`../lean/HeightNormalization.lean`](../lean/HeightNormalization.lean). Declaration counts across the bundle: `1,101` (v1 lock in `AUDIT_41_REPORT.md`), `1,121` (local `def`/`structure`/`inductive` count here), `1,162` (v2 lock in `../locks/DAY0_LOCK_V2_ALPOGE41.json`, including inductives and cross-namespace duplicates).

**Résumé (5 lignes)**
1. **Verdict** : corpus de `41` fichiers Lean 4 (`7 424` lignes, `1 121` définitions locales), `41/41` compilés hors ligne sous WSL Linux (`v4.34.0-rc2`, `0` erreur, `1` `sorry` par fichier), **`0` `axiom`, `0` `opaque`, `0` `admit`, `0` `native_decide`**.
2. **Effectivité blindée (`effectivity-audit`)** : aucun raccourci classique direct (`Classical.choice` / `Classical.dec`) n'atteint les énoncés finaux ; `9/41` fichiers portent des gardes explicites (`Computable`, `Computable₂`, `ComputablePred`, `Partrec`), et les autres fixent des bornes closes (`tower`, `ack`, `jump`).
3. **Auto-vérifications internes anti-vacuité (`effectivity-audit`)** : `12/41` fichiers embarquent dans `Statement` des clauses de non-vacuité / bonne définition (`WellDefined`, `GlobalModel`, `SizedDataExist`, `AdditionLawsExist`, `AllVarietiesOccurInFamilies`, `SlopeSharp`, `PsiExists`, `SectionIdentities`, `DegreeIdentities`, `NodeIdentities`, `FibreIdentities`, `RankEq`, `LogFormsAreDivisorial`).
4. **Normalisation des hauteurs (`Mathlib.Height`)** : `12` fichiers divisent `logHeight`/`logHeight₁` par `finrank ℚ F` (avec `log |discr F| / finrank ℚ F`) tandis que `5` fichiers (`BombieriLangHypersurface`, `EffectiveFaltings`, `EffectiveFaltingsCosets`, `FourTermEquation`, `ShafarevichVarieties`) travaillent en hauteur relative homogène avec `log |discr F|` non divisé — cohérence interne vérifiée par lecture directe ; contrôle `#print Height.logHeight₁` sur Mathlib `v4.34.0-rc2` en cours côté Independent Audit Pass.
5. **Graphe de relations & témoins FLINT/Arb** : `186` noms de définitions partagés, `162` clusters de clones exacts, `62` paires candidates à des ponts d'implication Lean ; audit FLINT/Arb `0.9.0` (80 chiffres) vérifié sur 4 triplets `abc` de haute qualité + 1 témoin de Masser (`ε = 0`) (Reyssat `q = 1.62991...`) et témoin exact de non-injectivité à `n = 3` pour `FueterPolyaExplicit` (`(-39)^3 + 3·5^3 = (-36)^3 + 3·(-16)^3 = -58944`).

---

## 1. Surface de confiance (mesurée par `static-auditor audit` v0.3)

Source machine : [static_audit.json](../runs/static_audit.json) et [alpoge41_vacuity.json](alpoge41_vacuity.json).

| Indicateur | Valeur mesurée | Statut |
|---|---|---|
| Fichiers compilés (`v4.34.0-rc2`) | `41 / 41` (`rc=0`) | PASS |
| `sorry` / `admit` / `axiom` / `opaque` | `41` / `0` / `0` / `0` | Clean (`1` `sorry`/fichier) |
| `native_decide` / `unsafe` / `extern` | `0` / `0` / `0` | Clean |
| Définitions locales (`def`/`structure`/`inductive`) | `1 121` | À auditer par famille |
| Fichiers avec gardes `Computable`/`Partrec` | `9 / 41` | Effectivité protégée |
| Fichiers avec clauses internes anti-vacuité | `12 / 41` | Auto-cohérence embarquée |

## 2. Points clés de la lecture croisée (41/41 fichiers lus)

1. **`ArtinHolomorphy.lean`** : formalise la conjecture d'holomorphie d'Artin (fonctions $L$ d'Artin, avec `module` + `public import Mathlib.*`), et non la conjecture d'Artin sur les racines primitives (qui était la cible ambiguë de notre 5e fichier salle blanche `ArtinPrimitiveRoot.lean`).
2. **Clauses anti-vacuité exemplaires** :
   - `BogomolovMiyaokaYau.lean` : impose `GlobalModel` (existence d'une courbe stable sur $\mathcal{O}_{\mathbb{Q}}$ de genre $\ge 2$) + `SectionIdentities`, `DegreeIdentities`, `NodeIdentities`, `RankEq`, `FibreIdentities` directement dans `Statement`.
   - `VojtaConjecture.lean` : impose `∃ g, Nonempty (Data K D A g)` et `Δ.exceptional e ≠ Set.univ` + `∃ N, Δ.IsModulus ...`.
   - `ZilberPinkConjecture.lean` : impose `PureShimura.WellDefined` et `OptimalSubvarieties.ZilberPinkHolds`.
   - `HeightConjecture.lean` : impose `AllVarietiesOccurInFamilies` et `SlopeSharp` (optimalité de la pente $g/2$).
   - `SharpMordellConjecture.lean` : impose `Complete`, `PsiExists`, `Comparable`, `FiniteBad`, `DiscIsPsi`, `PsiFibre`.
   - `TorsionConjecture.lean` : impose `CMFieldProperties` (toute racine de l'unité et tout corps totalement réel ou CM vérifie `IsCM`).
3. **Vérifications algébriques fines (Tate / Faltings / Tamagawa / Siegel)** :
   - `SzpiroConjectureSharp.lean` : algorithme de Tate `IsTateForm` vérifié jusqu'à $p = 2, 3$ (`cubicDisc` modulo $p^7$, `b_6` modulo $p^{n+4}$ pour $I_n^*$ impair, $a_4^2 - 4 a_2 a_6$ modulo $p^{n+5}$ pour $I_n^*$ pair — exact même en caractéristique 2).
   - `SzpiroConjectureSharp.lean` : intégrale archimédienne `curveArea W = 2 * ∫ x : ℂ, ‖twoCubic W x‖⁻¹` convergente aux pôles simples et à l'infini, correspond bien au double revêtement $E(\mathbb{C}) \to \mathbb{P}^1(\mathbb{C})$ pour la norme de Faltings.
   - `LangSilvermanConjecture.lean` : `Embedding.height` gère les cartes hors domaine via `sectionValue = 0` (`logHeight 0 = 0` absorbé par `⨆ j`), et la division par $n^2$ dans `Embedding.canon` annule toute composante antisymétrique du fibré ample.
   - `EffectiveMordellSharp.lean` : `∀ m, absoluteLogHeight (G.coeff m) ≤ H` force automatiquement $H \ge 0$ via les monômes à coefficient nul (`logHeight₁ 0 = 0`), bloquant tout contournement $H < 0$.

## 3. Graphe d'implications internes (`static-auditor relations`)

Source machine : [alpoge41_relations.json](alpoge41_relations.json) (`186` noms partagés, `162` clusters de clones exacts, `62` paires candidates).

| Paire candidate | Défs partagées | Nature du lien |
|---|---:|---|
| `ZilberPinkConjecture` ↔ `ZilberPinkHeights` | `34` | Modèles projectifs et hauteurs optimales |
| `SzpiroConjecture` ↔ `SzpiroConjectureSharp` | `26` | Modèles de Tate, conducteur, version `Sharp` |
| `HeightConjecture` ↔ `LangSilvermanConjecture` | `24` | `AbelianVariety`, `SmoothModel`, `TopFormModel` |
| `BombieriLangConjecture` ↔ `BombieriLangHypersurface` | `18` | `ProjVariety`, `BigDivisorial`, `OneHypersurface` |
| `EffectiveFaltings` ↔ `EffectiveFaltingsCosets` | `13` | `OffCosetsWith`, `AdditionLawsExist`, `OffCutCosetsWith` |
| `UniformMordellCount` ↔ `UniformMordellCountSharp` | `9` | `SmoothCurve`, `UniformPoints`, bornes `ack`/`jump` |
| `SkolemProblem` ↔ `SkolemPositivity` | `7` | `IsLinearRecurrence`, `skolemPeriod`, `torsionBound` |
| `EffectiveMordell` ↔ `MordellPlaneCurves` | `5` | `AlgebraicNumbers`, `Genus`, `HasLargeHeight` |

## 4. Audit FLINT/Arb des constantes explicites et témoins extrémaux

Source machine : [alpoge41_arb_audit.json](alpoge41_arb_audit.json) (`python-flint 0.9.0`, `80` chiffres décimaux).

- **Record `abc` (Reyssat 1987)** : $(2, 3^{10}\cdot 109, 23^5)$, $\operatorname{rad} = 15\,042$, qualité certifiée $q \in [1.6299116841\dots \pm 3.07\times 10^{-80}]$ ; à $\varepsilon = 1/2$, $c / \operatorname{rad}^{3/2} \approx 3.489 \ll \operatorname{tower}(3, 102)$.
- **Échelles des tours explicites** :
  - `AbcInequalityRationals` ($n=0$) : $\operatorname{tower}(3, 90) = 2^{2^{2^{90}}}$, $\log_{10}(\log_2\log_2 K) \in [27.0926996\dots \pm 2.53\times 10^{-79}]$.
  - `EffectiveMordellSharp` (`SmoothPlane`, $N=4, d=1$) : $\log_{10}(60^{4\times 10^{15}}) \in [7.112605\times 10^{15} \pm 7.65\times 10^{-65}]$.
  - `SerreUniformityQuestion` (`RatAbove`) : $2^{2^{161}}$, $\log_{10}\log_{10} B \in [47.944439\dots \pm 5.88\times 10^{-79}]$.
  - `FueterPolyaExplicit` (`InjectiveFrom 421`) : $n$ impair $\ge \operatorname{tower}(6, 421)$ ; témoin exact de nécessité de la borne inférieure à $n = 3$ impair : $(-39)^3 + 3\cdot 5^3 = (-36)^3 + 3\cdot(-16)^3 = -58\,944$.
  - `ErdosSzemeredi` : tour de hauteur `9`.
