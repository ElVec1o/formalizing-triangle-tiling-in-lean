-- Draft/LaczFormalCombi7.lean -- Laczkovich, DCG 48 (2012), Lemma 3.8 for an ARBITRARY model labelling (relabelling lemma).
--   `lem38_rect_any`: T a congruent dissection of a rectangle (`PolyTiling N 4`, all angles pi/2) whose model has its right angle at ANY vertex k.
--   With sigma = swap 2 k (so sigma 0, sigma 1 are the two acute vertices), the ratio of the rectangle's sides is a rational multiple of
--   sideOpp(sigma 0)/sideOpp(sigma 1) (= the ratio of the two legs), in one of the two orders.  Proof: relabel the model by sigma, apply `lem38_rect_all`.
--   Uses no [1, Thm 2] and no [1, Thm 23] (neither is needed in this chain, see Combi4b `iso_rect_arith`).
-- NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, Lemma 3.8), Beeson, Beeson-Zhang.
import Erdos634.Draft.LaczFormalCombi6

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement
open Erdos634.Draft.LaczFormal.RG

namespace Erdos634.Laczkovich.Combi4

theorem lem38_rect_any {N : ℕ} (T : PolyTiling N 4) (hang : ∀ i, T.P.angle i = Real.pi / 2)
    (k : Fin 3) (hk : T.C.model.angleAt k = Real.pi / 2) :
    (∃ q : ℚ, T.P.side 0 / T.P.side 3 = q * (sideOpp T.C.model (Equiv.swap 2 k 0) / sideOpp T.C.model (Equiv.swap 2 k 1))) ∨
    (∃ q : ℚ, T.P.side 3 / T.P.side 0 = q * (sideOpp T.C.model (Equiv.swap 2 k 0) / sideOpp T.C.model (Equiv.swap 2 k 1))) := by
  set σ : Equiv.Perm (Fin 3) := Equiv.swap 2 k with hσ
  let T' : PolyTiling N 4 := ⟨relabel T.C σ, T.P, T.region_eq⟩
  have hγ : T'.C.model.angleAt 2 = Real.pi / 2 := by
    show angleAt (relabel T.C σ).model 2 = _
    rw [relabel_angleAt, hσ, Equiv.swap_apply_left]; exact hk
  have h := lem38_rect_all T' hang hγ
  have e0 : sideOpp T'.C.model 0 = sideOpp T.C.model (σ 0) := relabel_slen T.C σ 0
  have e1 : sideOpp T'.C.model 1 = sideOpp T.C.model (σ 1) := relabel_slen T.C σ 1
  rw [e0, e1] at h
  exact h

end Erdos634.Laczkovich.Combi4

#print axioms Erdos634.Laczkovich.Combi4.lem38_rect_any
