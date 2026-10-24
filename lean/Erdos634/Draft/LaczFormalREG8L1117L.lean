-- Draft/LaczFormalREG8L1117L.lean -- BM-L1117 chunk L: THE POLYGON-LEVEL THEOREM (Beeson Lemma 11.17 for the polygon form of the isosceles triangle).
--   `l11_17_poly`: base `X0 -> X1` (side k+1), legs `X1 -> B` (side k+2) and `B -> X0` (side k), walks of tiles along the three sides, with the boundary tiling correspondence made formal as
--   c-step counts: ONE c step on each leg, AT MOST TWO on the base.  Then False.
--   Structure of the proof: at X0 the corner tile T1 has its c edge on the base (else `leg2_last_not_c`), at X1 likewise (else `leg1_first_not_c`); then `base_pigeon`.
-- NOTE, UNAUDITED.  Credit: Beeson (arXiv 1206.1974 v7, Lemma 11.17), Beeson-Rosu, Zhang, Laczkovich.
import Erdos634.Draft.LaczFormalREG8L1117K

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement

namespace Erdos634.Draft.LaczFormal.RG

variable {N M : ℕ} [NeZero M]

theorem l11_17_poly {C : CongruentRegionDissection N} [HasFansC C.toRegionDissection] {P : ConvPoly 3} {idx : Fin N → Equiv.Perm (Fin 3)} (S : Ctx C P idx) (k : Fin 3)
    (hX0 : P.angle (k + 1) = C.model.angleAt 0) (hX1 : P.angle (k + 1 + 1) = C.model.angleAt 0)
    (hBang : P.angle (k + 1 + 1 + 1) = Real.pi - 2 * C.model.angleAt 0)
    {L0 L1 L2 : List (Fin N × Plane × Plane)}
    (W0 : WalkT C.toRegionDissection (toV2 (P.e (k + 1))) (P.v (k + 1)) (P.v (k + 1 + 1)) L0)
    (W1 : WalkT C.toRegionDissection (toV2 (P.e (k + 1 + 1))) (P.v (k + 1 + 1)) (P.v (k + 1 + 1 + 1)) L1)
    (W2 : WalkT C.toRegionDissection (toV2 (P.e k)) (P.v k) (P.v (k + 1)) L2)
    (hlegs : dist (P.v (k + 1 + 1)) (P.v (k + 1 + 1 + 1)) = dist (P.v k) (P.v (k + 1)))
    (h0 : ccs C L0 ≤ 2) (h1 : ccs C L1 = 1) (h2 : ccs C L2 = 1) : False := by
  obtain ⟨e, rest0, rfl⟩ : ∃ e rest, L0 = e :: rest := List.exists_cons_of_ne_nil (walk_ne_nil C.toRegionDissection P (k + 1) W0)
  obtain ⟨j, X0', U1⟩ := e
  obtain ⟨hX0e, hS1, -⟩ := walkT_cons_inv' W0
  subst hX0e
  obtain ⟨L'', e2, hL2e⟩ := (List.eq_nil_or_concat' L2).resolve_left (walk_ne_nil C.toRegionDissection P k W2)
  obtain ⟨j2, U2, Y2⟩ := e2
  subst hL2e
  obtain ⟨-, hS2, hY2⟩ := walkT_last_inv W2
  subst hY2
  obtain ⟨-, hd0⟩ := corner_c_dichotomy S k hX0 hS1 hS2
  have hfirst0 : ∃ j' R rest, ((j, P.v (k + 1), U1) :: rest0) = (j', P.v (k + 1), R) :: rest ∧ dist (P.v (k + 1)) R = slen C 2 := by
    rcases hd0 with hc | hc
    · exact ⟨j, U1, rest0, rfl, hc⟩
    · exact (leg2_last_not_c S k hX0 hX1 hBang W0 W1 W2 hlegs h2 ⟨L'', j2, U2, rfl, hc⟩).elim
  obtain ⟨e', rest1, rfl⟩ : ∃ e rest, L1 = e :: rest := List.exists_cons_of_ne_nil (walk_ne_nil C.toRegionDissection P (k + 1 + 1) W1)
  obtain ⟨j', X1', U1'⟩ := e'
  obtain ⟨hX1e, hS1', -⟩ := walkT_cons_inv' W1
  subst hX1e
  obtain ⟨L', e3, hL3⟩ := (List.eq_nil_or_concat' ((j, P.v (k + 1), U1) :: rest0)).resolve_left (List.cons_ne_nil _ _)
  obtain ⟨j3, U3, Y3⟩ := e3
  have W0' := W0
  rw [hL3] at W0'
  obtain ⟨-, hS3, hY3⟩ := walkT_last_inv W0'
  subst hY3
  obtain ⟨-, hd1⟩ := corner_c_dichotomy S (k + 1) hX1 hS1' hS3
  have hlast0 : ∃ L''' jj S', ((j, P.v (k + 1), U1) :: rest0) = L''' ++ [(jj, S', P.v (k + 1 + 1))] ∧ dist S' (P.v (k + 1 + 1)) = slen C 2 := by
    rcases hd1 with hc | hc
    · exact (leg1_first_not_c S k hX0 hX1 hBang W0 W1 W2 hlegs h1 ⟨j', U1', rest1, rfl, hc⟩).elim
    · exact ⟨L', j3, U3, hL3, hc⟩
  exact base_pigeon S k hX0 hX1 W0 W1 W2 hfirst0 hlast0 h0

end Erdos634.Draft.LaczFormal.RG

#print axioms Erdos634.Draft.LaczFormal.RG.l11_17_poly
