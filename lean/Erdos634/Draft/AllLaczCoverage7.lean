-- Draft/AllLaczCoverage7.lean -- aggregator for blocker B1 (Laczkovich Combinatorica 10 (1990), Lemma 3 geometry):
--   F1   vertical sections of a sorted triangle, pure real arithmetic (sec_exists, tent)
--   F2   Tri bridge: barycentric coordinates, carrier/interior, sorted reindexing, sec_tile
--   F3   sum of section lengths of a region dissection off the vertex abscissas (sum_sections)
--   F4a  concave function affine on both sides of x1: no jump, slope can only drop (slope_lemma)
--   F4b  vertical section length of a convex compact set is concave (lsec_concave)
--   F5   one tile seen from x1: leftData/rightData, classification, coefficients in F
--   F6a  Balance from finite families
--   F6b  lemma3_sorted
--   F6c  lemma3_geometry (Lemma 3 for RegionDissection of a convex region), abscissas_in_field
--   F7   witness (one-tile dissection of (0,0),(1,1),(2,0)): hypotheses satisfiable, W_balance
-- NOT in All (memory).  NOTE, UNAUDITED.  Credit: Laczkovich (Combinatorica 10 (1990); DCG 48 (2012)), Beeson-Zhang.
import Erdos634.Draft.LaczFormal1990F1
import Erdos634.Draft.LaczFormal1990F2
import Erdos634.Draft.LaczFormal1990F3
import Erdos634.Draft.LaczFormal1990F4a
import Erdos634.Draft.LaczFormal1990F4b
import Erdos634.Draft.LaczFormal1990F5
import Erdos634.Draft.LaczFormal1990F6a
import Erdos634.Draft.LaczFormal1990F6b
import Erdos634.Draft.LaczFormal1990F6c
import Erdos634.Draft.LaczFormal1990F7
import Erdos634.Draft.LaczFormal1990F8
