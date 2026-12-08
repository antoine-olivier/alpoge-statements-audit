<!-- L1 -->
# Banc de preuves sur les zéros de suites

Pour plus de onze mille suites de nombres, nous avons prouvé la liste des zéros. Un second programme a relu chaque preuve sans trouver d'erreur.

---
<!-- L2 -->
## Les chiffres

- **Résultat** : 11 001 suites traitées, 11 001 certifiées, soit 100 %. Aucun faux certificat.
- **Contrôle** : un second programme, écrit à part, a relu chaque certificat. Il en a accepté 11 001 sur 11 001.
- **Berstel** : la suite de référence a 6 zéros, aux indices 0, 1, 4, 6, 13 et 52. Ils sont tous retrouvés, et la liste est prouvée complète.
- **Limite** : le 100 % dépend du nombre de nombres premiers essayés, jusqu'à 29 989. Avec les premiers inférieurs à 400, le taux tombe à 68 % sur un échantillon.
- **Reste ouvert** : aucune suite n'est restée non certifiée. Les cas durs d'ordre 5 sont listés en annexe.

Une suite d'ordre k se calcule à partir de ses k valeurs précédentes. Un certificat est la preuve, donnée par un nombre premier p, que la liste des indices où la suite vaut zéro est complète. Tout est mesuré. Sources : `summary.json` et `verify_result.json`.

### Corpus et certification

| Ordre | Suites | Certifiées |
|---|---|---|
| 3 | 4 001 | 4 001 |
| 4 | 3 500 | 3 500 |
| 5 | 3 500 | 3 500 |
| Total | 11 001 | 11 001 |

L'ordre 3 compte une suite de plus que prévu : Berstel, suite numéro 0.

### Deux façons d'être certifiée

La première est l'obstruction : la suite n'a aucun zéro entier, et un nombre premier suffit à le prouver. La seconde est « avec zéros » : on retrouve tous ses zéros, et on prouve qu'il n'y en a pas d'autre.

| Ordre | Par obstruction | Avec zéros |
|---|---|---|
| 3 | 3 391 | 610 |
| 4 | 2 841 | 659 |
| 5 | 2 067 | 1 433 |

### Nombre de zéros entiers par suite

Un zéro entier est un indice n, positif ou négatif, où la suite vaut 0.

| Ordre | Maximum | Répartition, zéros : suites |
|---|---|---|
| 3 | 6, Berstel | 0 : 3 391, 1 : 557, 2 : 49, 3 : 3, 6 : 1 |
| 4 | 3 | 0 : 2 841, 1 : 597, 2 : 58, 3 : 4 |
| 5 | 7 | 0 : 2 067, 1 : 1 133, 2 : 270, 3 : 26, 4 : 2, 6 : 1, 7 : 1 |

### Temps

La génération a pris 267,5 s et la vérification indépendante 305,2 s, sur 12 processus en parallèle.

Temps cumulé : 3 199 s en génération et 3 650 s en vérification, soit 0,33 s par suite. Le premier passage sans tests négatifs avait pris 269,2 s ; pic mémoire non mesuré.
<!-- L3 -->
## Méthode, code et limites

### Ce que prouve un certificat

Un certificat contient un premier p, une période L et une liste de disques. Il prouve que la liste annoncée des zéros entiers est complète pour tout n dans Z, négatifs compris.

- On choisit p qui ne divise pas a_k, et L tel que M^L soit congru à I modulo p^e. M est la matrice compagnon. Le nombre e vaut 1 pour p impair et 2 pour p = 2.
- Sur chaque classe n0 modulo L, la suite s'écrit u(n0 + S·y) = Σ c_j y^j, avec S = L·p^t. Cette série converge p-adiquement.
- On borne la valuation de chaque coefficient : v_p(c_j) ≥ j·E − ⌊(j−1)/(p−1)⌋, avec E = e + t.
- Au-delà d'un indice J, la valuation dépasse la précision K, qui vaut 40 ou 100. On jette cette queue.

Ensuite :

- Le théorème de Strassmann donne N, un majorant du nombre de zéros p-adiques du disque.
- Si N égale le nombre de zéros entiers déjà vérifiés dans le disque, il n'y en a pas d'autre.
- Un disque dont u(n0) a une valuation inférieure à E est vide d'office. C'est l'obstruction locale.
- Si un disque n'est pas clos, on le découpe en p disques plus petits, jusqu'à la profondeur 8.

Tout zéro entier est aussi un zéro p-adique. Aucune borne archimédienne n'est donc nécessaire.

### Générateur et vérificateur sont deux programmes distincts

- `skolem_certify.py` fabrique le corpus et les certificats. Il utilise python-flint pour les tests de corpus et pour l'ordre de M modulo p.
- `verify_certificates.py` n'utilise que la bibliothèque standard de Python. Il calcule les coefficients par puissances de x dans l'anneau des polynômes modulo χ. Ce chemin diffère de celui du générateur.
- Le vérificateur refait le crible des zéros entiers sur [−50 000, 50 000] modulo 2^127 − 1 avec confirmation exacte. Le générateur ne cherche que jusqu'à 2 000 dans chaque sens.
- Le vérificateur rejette un certificat dont une liste de zéros n'est pas triée. Il le rejette aussi si le crible trouve un zéro hors de la plage annoncée.
- Aucun flottant ne sert à décider, dans aucun des deux programmes.

### Premiers utilisés

| Ordre | Premier médian | Premier maximal |
|---|---|---|
| 3 | 13 | 6 361 |
| 4 | 109 | 13 001 |
| 5 | 1 223 | 29 297 |

En ordre 5, 1 916 suites sur 3 500 ont besoin d'un premier au moins égal à 1 000.

### Le taux dépend des premiers permis

Mesuré pendant le réglage sur 451 suites : 150 par ordre, plus Berstel. Ce tirage a la même graine et les mêmes plages que le banc final. Il contient les mêmes suites en ordre 3 seulement. Les 150 suites d'ordre 4 et les 150 d'ordre 5 ne sont pas dans le banc final.

| Premiers permis | Certifiées sur 451 | Dont ordre 5, sur 150 |
|---|---|---|
| p < 400 | 307, soit 68 % | 43 |
| p < 1 000 | 360, soit 80 % | 65 |
| p < 3 000 | 413, soit 92 % | 112 |
| p < 30 000 | 451, soit 100 % | 150 |

Le 100 % du banc final est donc une mesure indépendante du réglage pour les ordres 4 et 5.

### Empreintes SHA-256

- `corpus.jsonl` : `9686d38f145a647ead7070b7c839c9aac13b768a73c0a5f1f72892af8a9e3548`
- `skolem_bench.jsonl` : `fb08addf98fd214068209d081d72630383fcd131778479e15b71bc2ff9552c09`

Le banc est écrit dans l'ordre du corpus. L'empreinte du banc n'a pas été comparée entre deux rejeux complets.

### Cas durs d'ordre 5

Aucune suite n'est restée non certifiée : `uncertified_frontier.jsonl` est vide. Les quinze suites d'ordre 5 qui ont demandé les plus grands premiers sont dans `summary.json`, clé `cas_durs_ordre5_plus_grands_premiers`. La première est `k5-01930`, avec p = 29 297 et L = 14 648.

### Auto-tests du vérificateur : 37 sur 37 réussis

Ils portent sur des certificats volontairement faussés. On retire un zéro, on en invente un, ou on décale le degré de 1. On remplace L par L + 1, ou la précision par une valeur trop petite.

On retire une feuille, ou toutes. On prend un p qui divise a_k, ou un p non premier. On tronque la plage, ou on rend un disque incohérent. Tous ces certificats sont rejetés.

Dix tests visent les zéros négatifs, sur les suites `k3-00772` et `k5-01925`. On retire un zéro négatif, on en invente un, ou on inverse l'ordre de la liste. Le crible arrière et la couche p-adique seule rejettent chacun ces cas.

Un zéro placé après la plage annoncée est détecté par le crible jusqu'à 50 000.

### Un incident pendant la vérification

Au premier passage complet, 4 suites sur 11 001 ont été rejetées : `k3-00772`, `k4-00998`, `k5-01058` et `k5-01925`, sans aucun zéro oublié. Le générateur et le crible écrivaient les zéros négatifs en ordre décroissant, alors que la règle du vérificateur exige l'ordre croissant.

La correction met l'ordre croissant dans le générateur et trie le crible du vérificateur. La rigueur de la comparaison n'a pas changé.

Le banc a été entièrement régénéré, puis revérifié : 11 001 acceptés, 0 rejet. Les tests sur les zéros négatifs ont été ajoutés après l'incident, puis la vérification complète a été rejouée. Les chiffres de ce rapport viennent de ce dernier passage.

### Limites connues

1. **Racines p-adiques non entières.** Une telle racine empêche d'atteindre la borne de Strassmann avec des zéros entiers. Seule une obstruction locale, avec un autre premier, permet de conclure. Le taux dépend donc des premiers essayés, d'où le tableau des réglages.
2. **Piste future.** Une borne archimédienne sur la plus grande racine, suivie d'un crible fini, supprimerait cette dépendance. Elle n'est pas faite ici.
3. **Non-dégénérescence.** Le corpus garde les suites d'ordre minimal exact, c'est-à-dire de déterminant de Hankel non nul. Il exige aussi que M^m ait un polynôme caractéristique sans facteur carré pour tout m ≤ 66. Ces tests sont dans le générateur seul, car un certificat ne les suppose pas.
4. **Portée du corpus.** Les coefficients sont dans [−10, 10] pour les ordres 3 et 4, et dans [−5, 5] pour l'ordre 5. Les valeurs initiales sont dans la même plage. Le taux ne s'étend pas à d'autres plages sans nouvelle mesure.
5. **Seuils.** La fiche standalone-check fixe 95 % visé et un arrêt sous 70 %. Le taux mesuré dépasse la cible, pour cette plage et ce jeu de premiers.

### Rejouer

Depuis ce dossier :

1. `python -I -X utf8 skolem_certify.py --out . --counts 4000,3500,3500 --workers 12`
2. `python -I -X utf8 verify_certificates.py --bench skolem_bench.jsonl --frontier uncertified_frontier.jsonl --workers 12 --ext 50000 --out verify_result.json`
3. `python -I -X utf8 build_report.py .`

Le code de sortie de l'étape 2 vaut 0 seulement s'il n'y a aucun faux certificat et si tous les auto-tests passent.

### Fichiers

- `skolem_certify.py`, `verify_certificates.py`, `build_report.py`
- `corpus.jsonl`, `skolem_bench.jsonl`, `uncertified_frontier.jsonl` qui est vide
- `summary.json`, `summary_generator.json`, `verify_result.json`
- Les dossiers `proto*` et `tune_*` sont des essais de réglage, non livrés.
