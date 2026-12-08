# Reçu d'audit — EulerBlowupPublic (Independent Audit Pass, 2026-12-08)

## Résumé (5 lignes)
1. **Les trois contrôles réussissent : 3/3.** `lake build` 4 203 jobs sans erreur ; `#print axioms TorusEuler.theorem11` = `[propext, Classical.choice, Quot.sound]` ; `leanchecker --fresh TorusEuler.Theorem11` code 0.
2. Le build a tourné dans le distro WSL Linux, pas dans le conteneur Docker (Docker Desktop bloqué par Windows, §1). Mathlib et batteries ont été mis aux révisions exactes d'Euler.
3. Audit statique de `Statement.lean` : aucune infidélité trouvée, import Mathlib seul.
4. Réserve : l'isolation réseau n'est pas celle d'un conteneur `--network none` (§2).
5. Restent hors de cette relecture : le manuscrit `cc.pdf` n'est pas comparé à l'énoncé.

## 1. Blocage Docker (note exacte, sans suite de débogage)
`com.docker.backend.exe.log` (09:06:32Z, 09:11:07Z) : `Wsl/Service/CreateInstance/MountDisk/HCS/E_ACCESSDENIED – Failed to attach disk <local-path>`. Blocage Windows/Hyper-V, hors périmètre ; écarté au profit d'un build WSL natif. Le conteneur `euler-build` n'a donc pas été lancé et le `chown` n'a pas servi (`proj` copié dans WSL à la place).

## 2. Build dans pinned WSL environment (mesuré)
| Élément | Valeur |
|---|---|
| Toolchain | Lean 4.34.0-rc2 (`6a10ac8c…`), `leanchecker` du même toolchain |
| Mathlib | `85e3a25e006c35636f0e53b0e9296caca2685bc0` = révision du manifeste Euler |
| batteries | `d54dddc581e08be364c278052863524bff7a99a9` = révision du manifeste Euler |
| Autres paquets | 7 sur 9 déjà à la bonne révision, copiés depuis `<pinned-lean-env>` |
| Écart avec `<pinned-lean-env>` | Mathlib `bbcd1968…` et batteries `7e23602c…` y diffèrent ; objets git d'Euler déjà présents en local, `git checkout --detach`, `.lake/build` effacé pour ces deux paquets, tout recompilé depuis les sources (pas de cache) |
| Matériel | `taskset -c 0-5` (6 cœurs), VM WSL 16 Go, RAM utilisée 1–5,4 Go |
| Durée | `lake build` 10:20:29 → 11:19:59 (59 min) ; axiomes 11:20 ; `leanchecker` jusqu'à 11:31 (~11 min) |
| Résultat build | 4 203 jobs, `lake_exit=0`, 0 `error:`, 0 `warning:`, 0 `declaration uses 'sorry'` |
| Axiomes | `'TorusEuler.theorem11' depends on axioms: [propext, Classical.choice, Quot.sound]`, `axioms_exit=0`, plus `example : Theorem11 := theorem11` accepté |
| leanchecker | `leanchecker_exit=0`, sortie vide (succès silencieux) |

Réserves :
- **Réseau** : pas de root dans pinned WSL environment (`sudo`, `unshare` refusés), donc pas d'isolation `--network none`. Mesures de remplacement : paquets déjà en place aux bonnes révisions (Lake n'a rien à télécharger), proxy mort `127.0.0.1:9`, `GIT_ALLOW_PROTOCOL=none`. Aucune requête réseau n'était nécessaire ; non prouvé par capture de trafic.
- Sortie vide de `leanchecker` : lue comme un succès (code 0), non recoupée par un test négatif.
- Le build n'utilise pas le conteneur `pinned Lean 4.34.0-rc2 container` : même toolchain, mais environnement différent.

## 3. Audit de fidélité de `TorusEuler/Statement.lean` (statique, lu en entier)
Fichier identique à celui de l'archive du commit `36d3961…` (`cmp`).

| Définition | Verdict | Note |
|---|---|---|
| `Vec3`, `Velocity`, `Pressure` | fidèle | ℝ³ euclidien ; champs dépendant du temps réel |
| `divergence` | fidèle | somme des ∂ᵢvᵢ |
| `curl`, `curlOfDerivative` | fidèle | 3 composantes recalculées = rotationnel standard |
| `IsEulerSolution` | fidèle | `∂ₜu + (u·∇)u + ∇p = 0`, **aucun forçage**, incompressible, pression périodique à moyenne nulle, lisse sur `[0,T)×ℝ³` |
| `IsMaximalEulerSolution` | fidèle | aucune prolongation lisse sur `[0,S)`, S>T, coïncidant avec u sur `[0,T)` |
| `HasOffOriginLimits` | fidèle | jets uniformément convergents sur tout compact hors origine, tous ordres |
| `EulerSingularityWitness` | fidèle | u₀ lisse, périodique, impaire, sans divergence ; u maximale, u(0)=u₀, impaire ; ∫‖∇u‖∞ = ∫‖rot u‖∞ = ⊤ ; u bornée ; ‖rot u(t,0)‖ → ∞ ; limites hors origine pour u et ∂ₜu |
| `Theorem11` | fidèle | existentiel sur (u₀, T, u, p), correct pour un théorème d'explosion |

Points de vigilance (aucun défaut démontré) :
- `Statement.lean` n'importe que Mathlib : ce qu'il faut croire = ce fichier + Mathlib + noyau Lean.
- `∞` sous `open scoped ContDiff` = C^∞ (pas analytique). Vérifiable maintenant dans le Mathlib épinglé de pinned WSL environment ; non fait.
- Clauses temporelles sur `Ico 0 T` : valeurs de u pour t ≥ T hors sujet. Non trivial : u = 0 est exclu par ‖rot u(t,0)‖ → ∞.
- **`LaterPrimaryCosts` n'appartient pas à l'énoncé** : `structure` à `TorusEuler/InductiveUniformStageEstimates.lean:22` (étape interne de la preuve, `Nonempty` prouvé en `Theorem11.lean:10`). Elle est couverte par le noyau et par les trois contrôles ci-dessus. Le `Classical.choice` de `Theorem11.lean:27` figure dans les axiomes standard.
- Non fait : comparaison avec le manuscrit gelé `cc.pdf` (non lu) : on prouve que l'énoncé Lean est fidèle à la physique, pas qu'il est celui du papier.

## 4. Empreintes SHA-256 (mesurées)
| Fichier | SHA-256 |
|---|---|
| Statement.lean | fff72620940fd1d4b7924d808954fe55fe3ca4d9c97c4970c40e26858e77c34a |
| Theorem11.lean | 57b312f7c4c911c5255664ea8dd195036c3673a88db7aaac99612d7a9945d484 |
| lakefile.toml | 3ec8e3cd65783529893c1ce67028facaca214f39b926664d04ec5dd59bce0ada |
| lake-manifest.json | 43b11f03c3196ad835f79c71af55ff043482b53573eb4cfa15dc4fffd5756576 |
| lean-toolchain | 8190e75a201741065fe508b28955dd64dd72d090babe5f70ce6848879d68ae88 |
| euler.zip (commit 36d3961161f8e7bba9cc8f671e5d0c4a27281239) | c9e531f32be16471a181969ec00cea2a33eabdf371c5ae79f72b08054dff5103 |
| logs-pinned WSL environment/build.log | 20fbe76fde47121b518cb639c09e8516c41276f604ce8d9fccd42d302757fa0c |
| logs-pinned WSL environment/axioms.log | 4d5d1f5b6b17214b05b0b998b42231a196fcb68bc9f9a8c898043d44e8b2915b |
| logs-pinned WSL environment/leanchecker.log | 6fbe069ea966987603dfa832180d225074fbd1684af97122379910128c5ea9a6 |
| logs-pinned WSL environment/prep.log | 397846397a25e1b51d65a64f29d491c014da9afdd34398988fcd4652c4f76e79 |
| run-lab.sh | ee2b5d3bc031393c9b65ef587ac5daa75e10a62b6802b5161398f67b9fddda36 |

## 5. Prédicat de réussite
`lake_exit=0` : **oui** · axiomes ⊆ {propext, Classical.choice, Quot.sound} : **oui** · `leanchecker_exit=0` : **oui** → **3/3**, avec les réserves du §2 (environnement pinned WSL environment, réseau non isolé par le système). Ne dit rien d'une comparaison avec le manuscrit. 
