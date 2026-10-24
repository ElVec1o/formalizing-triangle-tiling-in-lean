import Erdos634.Draft.LaczFormal9z
import Erdos634.Draft.LaczFormalIIcGenWitK
import Erdos634.Draft.LaczFormalIIcIsoWitM
import Erdos634.Draft.LaczFormalIVcRatWit4

/-!
# Laczkovich DCG 48 (2012), Theorem 2.1: every conclusion (i)-(ix) is attained by a regular tiling (instances)

NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Comput. Geom. 48 (2012), Thm 2.1 and the existence discussion on pp. 334-336), Beeson, Beeson-Zhang.
Formalization debt, not /goal progress.

`thm21_each_conclusion_attained`: for each K in 1..9 there is a polygon tiling `T` (`PolyTiling N M`) with `RegularPQ T.C` and `ConclK T.C T.P`:
(i) the 30-60-90 rectangle (`rTilingSqrt3`), (ii) and (iii) the 3-4-5 rectangle (9y), (iv) the side-3 triangle by 9 equilateral tiles (9z),
(v) the 204-tile octagon (`genTiling`), (vi) the hexagon `hexT` (10 tiles), (vii) the regular octagon (8 tiles), (viii) the 120/60 rhombus (9y),
(ix) the regular hexagon `rhexT` (12 tiles).  This is INSTANCE existence: the printed claim is the stronger "whenever A and (alpha, beta, gamma)
satisfy the conditions of the case, A has a regular tiling" (general construction); that general direction is proved here for none of the cases
except as instances (the printed proofs for (ii), (iii) cite Lemma 8 of Laczkovich DCG 19 (1998), (iv) cites DM 140 Thm 3.1; neither is formalized in
this form).  The printed text says case (ix) may fail to occur for every hexagon; the instance `rhexT` is the centrally symmetric one.
-/

open Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal.RG Erdos634.Draft.LaczFormal.GenWit Erdos634.Draft.LaczFormal.IsoWit

namespace Erdos634.Laczkovich9z2

theorem exists_concl1 : ∃ T : PolyTiling 2 4, RegularPQ T.C ∧ Concl1 T.C T.P :=
  ⟨rTilingSqrt3, rDiss_regular one_pos (Real.sqrt_pos.mpr (by norm_num)), caseV_Va_witness⟩

theorem exists_concl5 : ∃ T : PolyTiling 204 8, RegularPQ T.C ∧ Concl5 T.C T.P :=
  ⟨genTiling, genTiling_regular, genDiss_concl5⟩

theorem exists_concl6 : ∃ T : PolyTiling (2 + 2 + 2 + 2 + 2) 6, RegularPQ T.C ∧ Concl6 T.C T.P :=
  ⟨hexT, hexC_regular, hex_witness⟩

theorem exists_concl7 : ∃ T : PolyTiling 8 8, RegularPQ T.C ∧ Concl7 T.C T.P :=
  ⟨octTiling, octTiling_regular, lemma63_one_iso_octagon⟩

theorem exists_concl9 : ∃ T : PolyTiling (2 + 2 + 2 + 2 + 2 + 2) 6, RegularPQ T.C ∧ Concl9 T.C T.P :=
  ⟨rhexT, rhexC_regular, rhexT_concl9⟩

/-- **Each of the nine conclusions of Theorem 2.1 is attained by a regular tiling** (one explicit instance per conclusion). -/
theorem thm21_each_conclusion_attained :
    (∃ T : PolyTiling 2 4, RegularPQ T.C ∧ Concl1 T.C T.P) ∧
    (∃ T : PolyTiling 2 4, RegularPQ T.C ∧ Concl2 T.C T.P) ∧
    (∃ T : PolyTiling 2 4, RegularPQ T.C ∧ Concl3 T.C T.P) ∧
    (∃ T : PolyTiling 9 3, RegularPQ T.C ∧ Concl4 T.C T.P) ∧
    (∃ T : PolyTiling 204 8, RegularPQ T.C ∧ Concl5 T.C T.P) ∧
    (∃ T : PolyTiling (2 + 2 + 2 + 2 + 2) 6, RegularPQ T.C ∧ Concl6 T.C T.P) ∧
    (∃ T : PolyTiling 8 8, RegularPQ T.C ∧ Concl7 T.C T.P) ∧
    (∃ T : PolyTiling 2 4, RegularPQ T.C ∧ Concl8 T.C T.P) ∧
    (∃ T : PolyTiling (2 + 2 + 2 + 2 + 2 + 2) 6, RegularPQ T.C ∧ Concl9 T.C T.P) :=
  ⟨exists_concl1, Erdos634.Laczkovich9y.exists_concl2, Erdos634.Laczkovich9y.exists_concl3, Erdos634.Laczkovich9z.exists_concl4,
    exists_concl5, exists_concl6, exists_concl7, Erdos634.Laczkovich9y.exists_concl8, exists_concl9⟩

end Erdos634.Laczkovich9z2

#print axioms Erdos634.Laczkovich9z2.thm21_each_conclusion_attained
