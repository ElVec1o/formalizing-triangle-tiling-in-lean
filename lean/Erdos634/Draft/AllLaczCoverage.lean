-- Draft/AllLaczCoverage.lean -- aggregator for the 2026-10-22 Laczkovich coverage additions (second lane):
--   9a  DM 140 (1995) Lemma 3.2 + witnesses (Thm 3.1 instance)
--   9b  area/side identity, equilateral dilation          9c  DM 140 Thm 3.3 (n = |xy(x+2y)(y+2x)| k^2)
--   9d  DM 140 Thm 3.4 (odd exponents)                    9e  DM 140 Thm 5.4 (congruent form) and DCG 48 (2012) Thm 2.4
--   9g  DCG 48 (2012) Thm 3.4 (ii)                        9h  SWW (1991) Lemma 1 and Corollary 1
--   9i  DM 140 Thm 5.3 c(T) clause: classification, scalene, right isosceles   9j  altitude split of an isosceles triangle, c(T)=2 package
--   9k  witnesses for 9i, 9j (30-60-90 one-tile, 30-30-120 triangle)
--   9l  equiangular 2k-gon with equal opposite sides is centrally symmetric (rotation lemmas)   9m  DCG 48 (2012) Thm 2.4 with literal central symmetry
--   Combi1 DCG 48 Thm 3.6/Cor 3.7 constructive half (real grid tilings)   Combi2 arithmetic cores of Lemma 3.8 (cases 2/3, 3/4), Lemma 3.9 area step, Cor 3.7 arithmetic
--   9f  witnesses for 3.3, 3.4, 5.4, 2.4, 3.4(ii)
--   9n..9u DM 140 (1995) Thm 2.3 (Fig. 3: hull calculus, chart cover/disjointness, tiles, trapezoid, printed form, witness)   9v..9x DM 140 Thm 2.6 (six shapes, infinite family)
-- NOT in All (memory: imports Thm21Final).  NOTE, UNAUDITED.  Credit: Laczkovich, Beeson, Beeson-Zhang, Snover-Waiveris-Williams.
import Erdos634.Draft.LaczFormal9a
import Erdos634.Draft.LaczFormal9b
import Erdos634.Draft.LaczFormal9c
import Erdos634.Draft.LaczFormal9d
import Erdos634.Draft.LaczFormal9e
import Erdos634.Draft.LaczFormal9g
import Erdos634.Draft.LaczFormal9h
import Erdos634.Draft.LaczFormal9i
import Erdos634.Draft.LaczFormal9j
import Erdos634.Draft.LaczFormal9k
import Erdos634.Draft.LaczFormal9l
import Erdos634.Draft.LaczFormal9m
import Erdos634.Draft.LaczFormal9f
import Erdos634.Draft.LaczFormalCombi3c
import Erdos634.Draft.LaczFormal9u
import Erdos634.Draft.LaczFormal9x
import Erdos634.Draft.LaczFormal9y
import Erdos634.Draft.LaczFormalCombi4d
import Erdos634.Draft.LaczFormal9z
import Erdos634.Draft.LaczFormal9z2
import Erdos634.Draft.LaczFormalCombi5a
import Erdos634.Draft.LaczFormalCombi6
import Erdos634.Draft.LaczFormalCombi6w
import Erdos634.Draft.LaczFormalCombi7
import Erdos634.Draft.LaczFormal9z3
import Erdos634.Draft.LaczFormal9z4
import Erdos634.Draft.LaczFormal9z5
import Erdos634.Draft.AllLaczCoverage4
import Erdos634.Draft.LaczFormal9z6
import Erdos634.Draft.LaczFormal9z7
import Erdos634.Draft.LaczFormalDM140T53c
