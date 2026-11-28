# MO 161481 — angle solide minimal des pavages de R^3 par tétraèdres (rapport numérique)

Outils : Python 3.11, numpy, scipy 1.17.1 (disponible). Fichiers : `lib.py` (angle solide Van Oosterom–Strackee vectorisé, Delaunay périodique), `part1.py`/`part1.out`, `search.py` (+`log_k*.txt`, `best_k*.json`), `local.py`, `part3.py`/`part3.out`, `verify_bcc.py`.
Angle solide minimal d'un tétraèdre = min sur ses 4 sommets (dans un pavage, tout sommet de tuile est un sommet de pavage).

## Résultat principal
**Meilleure valeur trouvée : pi/6 = 0.523599, atteinte par le disphénoïde BCC. Aucun pavage battant pi/6 n'a été trouvé.** Rien n'est prouvé : ce sont des recherches numériques bornées.

## 1. Tuiles / pavages connus
| Pavage / tétraèdre | min angle solide | Méthode |
|---|---|---|
| Tétraèdre régulier (ne pave pas) | 0.551286 = arccos(23/27) | direct |
| Disphénoïde BCC (0,0,0),(2,0,0),(1,1,1),(1,1,-1) (= Sommerville n°1) | 0.523599 = pi/6 | direct ; et Delaunay du réseau BCC : 6 tétraèdres/cellule primitive, volume 4.0000002 = det (pavage vérifié), tous angles = 0.5236 (`verify_bcc.py`) |
| Quart d'octaèdre FCC (0,0,1),(0,0,-1),(1,0,0),(0,1,0) | 0.339837 | direct |
| Cube en 5 tétraèdres (alternance de parité entre cubes voisins) : central régulier 0.551286, 4 coins (0,0,0),(1,0,0),(0,1,0),(0,0,1) | 0.339837 | direct (pavage face à face par parité, raisonné, non re-triangulé numériquement) |
| Cube en 6 chemins (Kuhn/Freudenthal), ex. (0,0,0),(1,0,0),(1,1,0),(1,1,1) | 0.261799 = pi/12 | min sur les 6 |
| Moitié de S1 : (0,0,0),(2,0,0),(1,1,0),(1,1,1) | 0.261799 | direct |
| Orthoschème 1/48 du cube (centre, centre de face, milieu d'arête, sommet) | 0.261799 | direct (même forme que Kuhn) |
| Famille de Hill (rhomboèdres à 3 vecteurs égaux, coupés en 6 chemins), balayage de l'angle alpha | meilleur 0.522824 (alpha≈1.91) | balayage 171 valeurs |
| Kuhn sur parallélépipède quelconque, optimisé (300 départs Nelder–Mead) | 0.523599 = pi/6 | NM (retombe sur la config BCC) |
| Réseau « prisme triangulaire cisaillé » (Delaunay, balayage grossier) | 0.5004 | proxy, voir ci-dessous |

Notes d'honnêteté : (a) La numérotation de Sommerville n°2–4 : je n'ai pas les coordonnées de mémoire avec certitude ; je n'ai utilisé que n°1 (disphénoïde, sûr) et deux orthoschèmes (moitié de n°1, 1/48 du cube) qui sont dans la famille ; ne pas les attribuer précisément à « n°2/3/4 ». (b) Familles de Goldberg : je ne reconstruis pas ses familles exactes (prismes triangulaires tordus) ; je n'ai testé que la famille de Hill et un proxy (prisme triangulaire cisaillé, qui n'est pas la construction de Goldberg). Les familles de Goldberg contiennent des tuiles avec des tétraèdres très aplatis/pointus pour la plupart des paramètres, mais je ne l'ai pas vérifié. (c) Pavages acutangles d'Eppstein–Sullivan–Üngör : coordonnées inconnues de moi, non testés.

## 2. Tentative de battre pi/6 : Delaunay de ensembles périodiques
Méthode (`lib.periodic_delaunay_min`) : base réduite (réduction de réseau), patch 5x5x5 cellules avec k points/cellule, bruit 1e-7 pour casser les égalités sphériques, scipy Delaunay, on garde les tétraèdres dont le centre circonscrit est dans la cellule centrale (fenêtre décalée de (0.0123,0.0371,0.0719) pour éviter l'effet de bord), **contrôle : somme des volumes = det du réseau (sinon configuration rejetée, valeur 0)**. Optimisation : départs aléatoires, hill-climbing (150 pas) puis Nelder–Mead (400 itérations), 900 s par processus.

| k points/cellule | processus x restarts | meilleur min angle solide |
|---|---|---|
| 1 (réseaux) | 1 x 668 | 0.5235987 (= pi/6 à 1e-7 ; BCC) |
| 2 | 3 x ~333 | 0.523598 |
| 3 | 3 x ~227 | 0.523598 (autres processus : 0.5205, 0.5200) |
| 4 | 3 x ~170 | 0.4973 (0.4929, 0.4761) |

Aucune valeur > pi/6 ; pour k=2 et 3 plusieurs optima convergent vers pi/6 par le bas (ce sont des réseaux BCC dégénérés / supercellules). k=4 est sous-échantillonné (optimisation plus dure, 12 paramètres), donc non concluant.
Test de maximalité locale (`local.py`) : à partir du BCC (cellule à 2 puis 4 points), 300/200 perturbations aléatoires de taille eps = 1e-1…1e-3 : 100 % donnent un min < pi/6 (meilleur : 0.4179, 0.5102, 0.5227 pour eps = 0.1, 0.01, 0.001) : le BCC est un maximum local apparent, avec décroissance ~ linéaire en eps (coin).
Limites : (i) on n'explore que des triangulations de Delaunay ; aux égalités sphériques (réseau cubique, etc.) le bruit choisit arbitrairement une triangulation, et une triangulation non-Delaunay du même ensemble de points pourrait faire mieux ; (ii) le min étant discontinu, Nelder–Mead est peu fiable ; (iii) k>=4 et ensembles non périodiques non explorés ; (iv) fenêtre R=2 suffisante seulement si le contrôle de volume passe (rejet sinon).

## 3. Tétraèdre isolé
- 30 000 tétraèdres aléatoires gaussiens : max 0.4656.
- Optimisation locale (Nelder–Mead) depuis 400 départs aléatoires : meilleur 0.5512855844 contre arccos(23/27) = 0.5512855984 ; aucun dépassement du régulier (NM converge mal, seulement ~1 % à 1e-6 près). Cohérent avec « le régulier maximise le min », non prouvé ici.

## Conclusion
Meilleur pavage numérique : BCC disphénoïde, pi/6 = 0.5235988 (6 tétraèdres/cellule, 24 par sommet). Borne supérieure triviale : 0.5513 (régulier, qui ne pave pas). Aucun contre-exemple à l'optimalité de pi/6 trouvé, mais l'exploration (Delaunay périodique k<=4, tuiles classiques) est limitée ; pas de preuve. Pour re-vérifier : `python3 verify_bcc.py`, `python3 claude_check.py`.
