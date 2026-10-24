-- Draft/LaczFormalCombi6w.lean -- non-vacuity of `Combi4.lem38_rect_all` (Laczkovich DCG 48 (2012), Lemma 3.8): its hypotheses hold for the
-- 6-tile irregular tiling `Combi5.PT` of [0,3] x [0,sqrt 3] (the regular branch is exercised by `lem38_regular`'s own hypotheses on `rTilingSqrt3`, not restated here).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 48 (2012)), Beeson, Beeson-Zhang.
import Erdos634.Draft.LaczFormalCombi6
import Erdos634.Draft.LaczFormalCombi5a

open Erdos634.Draft.LaczFormal.RG Erdos634.Laczkovich.Combi4

namespace Erdos634.Laczkovich.Combi4

theorem lem38_rect_all_fires_irregular :
    (∃ q : ℚ, Combi5.PT.P.side 0 / Combi5.PT.P.side 3 = q * (Erdos634.TilePlacement.sideOpp Combi5.PT.C.model 0 / Erdos634.TilePlacement.sideOpp Combi5.PT.C.model 1)) ∨
    (∃ q : ℚ, Combi5.PT.P.side 3 / Combi5.PT.P.side 0 = q * (Erdos634.TilePlacement.sideOpp Combi5.PT.C.model 0 / Erdos634.TilePlacement.sideOpp Combi5.PT.C.model 1)) :=
  lem38_rect_all Combi5.PT Combi5.hang Combi5.hγ

end Erdos634.Laczkovich.Combi4

#print axioms Erdos634.Laczkovich.Combi4.lem38_rect_all_fires_irregular
