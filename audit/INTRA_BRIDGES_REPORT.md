# Ponts intra-corpus Alpoge (2026-12-08)

1. **Hauteur** : dans Mathlib, `Height.logHeight₁` dépend du corps : sur ℚ(i), la hauteur de 2 vaut le double de sa valeur sur ℚ. Prouvé au noyau Lean.
2. **Ponts** : 4 ponts compilent sans `sorry` (I1, I2, I3, I4). I2 est même une équivalence.
3. **Mutants** : les 2 mutants FueterPolya sont prouvés faux, avec un contre-exemple explicite pour chacun.
4. **Bilan** : 6 fichiers sur 6 compilent avec exit 0, 0 erreur et 0 avertissement. Les 30 théorèmes imprimés par `#print axioms` ne dépendent que de `[propext, Classical.choice, Quot.sound]`, sauf 1 qui dépend de `[propext, Quot.sound]`.
5. **Ressources** : pic mémoire anonyme de 524 Mo au plus, sous le plafond de 2 Gio. Zéro réseau, rien publié, l'archive n'a jamais été exécutée.

Machine-readable : [intra_bridges_summary.json](intra_bridges_summary.json). Note : les ponts `Bridge_I5`, `Bridge_I6` et les 3 vérifications de cas limites `Verify_*.lean` ont été ajoutés ensuite ; voir [../README.md](../README.md) pour le total consolidé (15 fichiers Lean, 50 théorèmes).

---

<!-- L1 -->
## Conclusion simple

La mesure de taille de la bibliothèque grandit avec le corps choisi, et les énoncés d'Alpoge en tiennent compte.

<!-- L2 -->
## Niveau 2 : chiffres et termes

- **Hauteur relative** : `logHeight₁ x` est la somme sur toutes les places de `K`, pondérée par `v.mult`, sans division par `[K:ℚ]`.
- **Hauteur absolue** : la même somme divisée par `[K:ℚ]`. Elle ne change pas quand on agrandit le corps.
- **Ce que le noyau a vérifié** :
  - pour tout corps de nombres `K` et tout `n ≥ 1` : `logHeight₁ (n : K) = [K:ℚ] · log n` ;
  - sur ℚ(i), un corps de degré 2 : `logHeight₁ 2 = 2 log 2`, contre `log 2` sur ℚ.
- **Variante absolue dans Mathlib** : elle existe à part, `NumberField.absMulHeight₁`, avec la puissance `(finrank ℚ ℚ⟮x⟯)⁻¹`.

<!-- L3 -->
## Niveau 3 : méthode, preuves, limites

### Chaîne d'outils (mesuré)

- Lean `v4.34.0-rc2`, commit `6a10ac8c22be`, et Mathlib `bbcd1968ee6950abe88b85dba6995da346c4b2a8`, dans WSL Linux, `<pinned-lean-env>`.
- `lean --stdin`, un fichier à la fois.
- Chaque `.lean` est envoyé encodé en base64 dans le script stdin. Rien n'est écrit dans WSL, à part un `mktemp` sous `/tmp`, supprimé ensuite.
- Le runner de compilation lit `RssAnon` et `VmRSS` toutes les 0,2 s et tue `lean` si `RssAnon` dépasse 2 Gio.
  - `VmRSS` vaut environ 6,8 Go : ce sont surtout les `.olean` de Mathlib projetés en mémoire et partagés dans le cache de pages.
  - On rapporte les deux chiffres.
- **Fichiers de pont** : assemblés automatiquement par script.
  - Les sources du corpus sont recopiées mot pour mot. Seules les lignes `import` et la ligne `theorem statement : Statement := sorry` sont retirées, avec exactement 1 retrait exigé.
  - Le sha256 de chaque source figure en en-tête.
  - L'assemblage est refusé s'il reste un `sorry`.
- **Fichier mutant** : le bloc a été recopié à la main, puis `diff` a confirmé qu'il est identique à `FueterPolyaExplicit.lean` (`VERBATIM_OK`).

### Tâche 1 : normalisation de `Height.logHeight₁` ([../lean/HeightNormalization.lean](../lean/HeightNormalization.lean), [log](../logs/HeightNormalization.log))

**Définitions imprimées par le noyau** (`#print`) :

- `logHeight₁ x = log (mulHeight₁ x)` ;
- `mulHeight₁ x = (∏ sur archAbsVal, avec multiplicité, de max (v x) 1) · ∏ᶠ sur nonarchAbsVal de max (v x) 1` ;
- `logHeight` et `mulHeight` : même forme pour un tuple, avec `⨆ i` ;
- `totalWeight K = archAbsVal.card`.

**Théorèmes, tous à 0 sorry** :

| Théorème | Énoncé | Axiomes |
|---|---|---|
| `logHeight₁_natCast_eq_finrank_mul` | `logHeight₁ (n:K) = [K:ℚ]·log n`, pour n ≥ 1 | std 3 |
| `logHeight_pair_eq_finrank_mul` | idem pour `logHeight ![n,1]` | std 3 |
| `finrank_quadField` | `[CyclotomicField 4 ℚ : ℚ] = 2` | std 3 |
| `logHeight₁_not_absolute` | valeur sur ℚ(i) ≠ valeur sur ℚ | std 3 |
| `divided_height_agrees` | divisé par le degré : les deux valent `log 2` | std 3 |
| `divided_height_natCast` | `logHeight₁ (n:K) / [K:ℚ] = log n`, pour tout K | std 3 |

« std 3 » désigne `[propext, Classical.choice, Quot.sound]`. Mesures : exit 0, RssAnon 466 Mo, 11,1 s (6 théorèmes vérifiés par `#print axioms`).

**Verdict prouvé** : `logHeight₁` est **relative**.

**Fait standard, non prouvé ici** : la définition d'Alpoge `absoluteLogHeight x := logHeight₁ x / finrank ℚ F` coïncide avec la hauteur logarithmique absolue de Weil. Elle est donc invariante par extension de corps, pour tout `x`.

- Le noyau le vérifie seulement sur les entiers naturels : `divided_height_natCast`.
- Le lien formel avec `NumberField.absMulHeight₁`, défini sur `ℚ⟮x⟯`, n'a pas été prouvé. C'est une estimation.

**Impact sur le corpus.** La classification vient de `alpoge41_vacuity.json`, recoupée par un grep des lignes réelles.

**Les 12 fichiers qui divisent par le degré.**

- 10 n'ont qu'un usage, et cet usage est divisé : AbcInequalityFields, AbcInequalityRelative, BombieriLangConjecture, EffectiveMordell, EffectiveMordellSharp, EffectiveShafarevich, LangSilvermanConjecture (tuple divisé par `finrank ℚ K`), MordellPlaneCurves, SzpiroConjectureSharp, UniformMordellCountSharp.
  - Pour ces fichiers, la normalisation est absolue et correcte, sous réserve du fait standard ci-dessus.
- **BombieriLangHeights** est mixte :
  - ligne 144 : divisé par `finrank ℚ F` ;
  - lignes 315, 319, 322, 329, 357, 361, 370 et 408 : relatif, contre `G (g + finrank ℚ F) · (1 + log|disc F|)` ou `C · (…)`.
- **SharpMordellConjecture** est mixte :
  - ligne 570 : relatif, contre `k · finrank F E · bound` ;
  - ligne 609 : différence de hauteurs divisée par `k · finrank ℚ E` ;
  - ligne 27 : `diffHeight` est relatif.
  - Le comptage par grep « divisé = 0 » est un faux négatif : la division porte sur la parenthèse.

**Les 5 fichiers qui ne divisent pas.** Dans chacun, la borne dépend du degré.

- BombieriLangHypersurface:152 : `G (g + finrank ℚ F)` ;
- EffectiveFaltings:104 : `B g (finrank ℚ F)` ;
- EffectiveFaltingsCosets:260, 282, 308 et 407 : `B g (finrank ℚ F)`, et `coeffHeight` relatif aux lignes 79 et 271 ;
- FourTermEquation:23 : `ack 13 (finrank ℚ F + n)`, et le membre de gauche `N · logHeight x` est comparé à `logHeight c⁻¹`, relatif lui aussi ;
- ShafarevichVarieties:52 et 224 : `(2 · finrank ℚ K)^G` et `κ = (2 · finrank ℚ K)^G(N+d)`.

**Lecture** : ces fichiers ne sont pas des bugs de normalisation. Une borne relative contre une constante qui dépend du degré reste un énoncé cohérent, qui n'est simplement pas le même que la version absolue. On n'a pas vérifié ici que les constantes choisies sont assez larges pour absorber le facteur `[F:ℚ]`. Ce point reste ouvert.

### Tâche 2 : ponts (`lean/Bridge_*.lean`, queues manuscrites dans [../lean/tails/](../lean/tails/))

**Constat commun** : chaque fichier du corpus redéclare ses propres structures, comme `SmoothCurve`, `AbelianVariety`, `Charts` ou `KodairaSymbol`. Ce sont des constantes distinctes au noyau, même quand leur corps est identique. On les identifie de deux façons :

- par dépliage (`exact`), pour les définitions ;
- par transport explicite champ par champ, pour les structures (`toSharp`, `toC`, `chartsToC`) ;
- par bijection, pour les types inductifs (`kmap`/`kinv`).

**I1 : `UniformMordellCountSharp.Statement ⇒ UniformMordellCount.Statement`** ([fichier](../lean/Bridge_I1_UniformMordellCountSharp_UniformMordellCount.lean), [log](../logs/Bridge_I1_UniformMordellCountSharp_UniformMordellCount.log))

- **Cœur arithmétique** : `ack11_le_degreeBound : ack 11 (b+5) ≤ degreeBound b`, où `degreeBound b = jump^[16] (b ↦ ack (4b+21) (b+5)) b`.
  - La preuve est purement symbolique, sans évaluer `ack` ni `jump`.
  - Elle repose sur une graine strictement inflationnaire, et `jump` domine `G`.
- **Théorèmes** : `count_to_uniformMordellCount` et `sharp_to_uniformMordellCount`, plus `genus_toSharp` et `card_point_toSharp`, obtenus par `rfl`.
- **Mesures** : exit 0, 4 théorèmes std 3, RssAnon 469 Mo, 8,1 s.

**I2 : `EffectiveMordell.…CurveHeights.Plane ⟺ MordellPlaneCurves.Statement`** ([fichier](../lean/Bridge_I2_EffectiveMordell_MordellPlaneCurves.lean), [log](../logs/Bridge_I2_EffectiveMordell_MordellPlaneCurves.log))

- C'est une équivalence : `plane_iff_mordellPlaneCurves`.
- Corollaire au niveau du corpus : `effectiveMordell_to_mordellPlaneCurves`.
- **Mesures** : exit 0, 4 théorèmes std 3, RssAnon 471 Mo, 5,0 s.

**I3 : `EffectiveFaltingsCosets` vers `EffectiveFaltings`** ([fichier](../lean/Bridge_I3_EffectiveFaltingsCosets_EffectiveFaltings.lean), [log](../logs/Bridge_I3_EffectiveFaltingsCosets_EffectiveFaltings.log))

- **I3a**, dans un même fichier : `cutOut_to_offCosets : CutOutInWeight ⇒ AckermannBounds.1` et `cutOut_and_list_to_ackermannBounds`.
- **I3b**, entre deux fichiers : `cosets_to_faltings : EffectiveFaltingsCosets.Statement ⇒ EffectiveFaltings.Statement`.
  - Témoin : `a := jump^[5] vojtaConst`, avec l'indice j = 5, ce qui donne `ack (12+5) = ack 17`.
  - Transport par `offCosets_transport` et `additionLaws_transport`.
- **Mesures** : exit 0, 5 théorèmes std 3, RssAnon 524 Mo, 10,4 s.

**I4 : `SzpiroConjectureSharp.OverRationals ⇒ SzpiroConjecture.OverRationals`** ([fichier](../lean/Bridge_I4_SzpiroSharp_Szpiro.lean), [log](../logs/Bridge_I4_SzpiroSharp_Szpiro.log))

- **Bijection** `kmap`/`kinv` entre les deux `KodairaSymbol`. Elle préserve :
  - `IsTateForm`, par `isTateForm_kmap`, avec un cas par symbole et `I*₀` séparé de `I*ₙ₊₁` ;
  - `componentCount`.
- **Conséquences** :
  - `oggValues_eq` : les deux ensembles d'Ogg sont égaux ;
  - `conductorExponent_eq` puis `conductor_eq` : les deux conducteurs sont égaux sur tout `E/ℚ` ;
  - `sharp_to_overRationals` : premier conjoint de la version forte ;
  - `sharpStatement_to_overRationals`.
- **Limite** : `OverField` et `ConstantComputable` ne sont pas pontés.
  - Les constantes `C` diffèrent : `7·2^2^((d+3)!^160·(36m+42)^2)+72` contre `7·tower(100(d+1))(d+36m+40)+72`.
  - Il faudrait une comparaison tour contre factorielle, hors périmètre.
- **Mesures** : exit 0, 5 théorèmes std 3, RssAnon 468 Mo, 9,8 s.

### Tâche 3 : mutants FueterPolyaExplicit ([fichier](../lean/Mutant_FueterPolya.lean), [log](../logs/Mutant_FueterPolya.log))

L'énoncé du corpus est `InjectiveFrom 421` : pour tout `n` impair avec `tower₆(421) ≤ n`, l'application `(x,y) ↦ xⁿ + 3yⁿ` est injective sur ℚ².

- **Mutant (a)**, sans `Odd n` : faux pour tout seuil `z` (`mutant_a_false`).
  - Avec `n = 2·tower₆(z)`, les points `(-1,0)` et `(1,0)` ont la même image.
  - Le cas `z = 421` est couvert par `mutant_a_false_at_421`.
- **Mutant (b)**, sans la borne de tour : faux pour `n = 3` (`mutant_b_false`).
  - Les points `(-39,5)` et `(-36,-16)` donnent tous deux `-58944` (`collision_n3`).
  - `three_lt_threshold : 3 < tower₆(421)` est prouvé symboliquement avec `[propext, Quot.sound]`. Ce témoin n'est donc exclu que par la borne.
- Chaque mutant affaiblit exactement une hypothèse (`statement_restricts_mutant_b`).
- **Mesures** : exit 0, 6 théorèmes, RssAnon 441 Mo, 4,1 s.

### Séparation preuve / estimation

| Affirmation | Statut | Où |
|---|---|---|
| `logHeight₁` est relative | **prouvé** au noyau | HeightNormalization |
| Hauteur divisée = hauteur de Weil absolue, pour tout x | **fait standard**, non prouvé | — |
| Égalité avec `absMulHeight₁` de Mathlib | **estimé**, non prouvé | — |
| I1, I2 (⟺), I3a, I3b, I4 | **prouvés**, 0 sorry | logs/ |
| Mutants (a) et (b) faux | **prouvés**, 0 sorry | logs/ |
| Constantes des 5 fichiers non divisés assez larges | **ouvert** | — |
| `OverField` Sharp ⇒ Szpiro | **non tenté** | — |

### Écarts et incidents

- **Faux négatif corrigé.** Une première version de `make_summary.py` marquait le fichier mutant en échec : le mot `sorry` y figure dans un commentaire. Le test retire désormais les commentaires Lean avant de chercher le mot.
- **Échec intermédiaire sur I4.** Le premier essai a échoué avec exit 1 : l'instance `Fact (Nat.Prime q)` manquait sous `funext`. Elle est maintenant fournie explicitement.
  - Pendant cet échec, `#print axioms` affichait quand même std 3 sans `sorryAx`.
  - Le critère de réussite est donc exit 0 et 0 erreur, pas seulement la liste des axiomes.
