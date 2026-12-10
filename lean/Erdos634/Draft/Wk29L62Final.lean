import Mathlib
import Erdos634.Draft.Wk27L62NoKite
import Erdos634.Draft.LaczFormalIIcG11i

/-!
# Wk29L62Final: Laczkovich, DCG 48 (2012), Lemma 6.2, clause "alpha != beta: no kites", WITHOUT the extra right-angle hypothesis (2026-11-22)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (DCG 48 (2012), Lemma 6.2), Beeson, Beeson-Zhang.

Closes the NAMED GAP of `Wk27L62NoKite.lemma62_alpha_ne_beta_print` (extra hypothesis `alpha, beta != pi/2`).  The right-angle subcases are VACUOUS inside the printed context
(G11h `angGen'_of_IIc`: `alpha = pi/2` or `beta = pi/2` would force `cos gamma` rational with `M gamma = 2 pi` from the corner count, impossible by Niven for `gamma < pi/2`, `gamma != pi/3`;
the same lemma gives `AngGen` minus `ne01`).  So the printed hypotheses alone suffice.  The corner count `M gamma = 2 pi` is derived from the printed context by `lemma61_core`, `corners_of_cntP0`,
`corner_angles_gamma`, exactly as in `iic_claim_of_parts` (G11i); here only the Lemma 6.2 conclusion is drawn.

* `lemma62_alpha_ne_beta_printed`: printed context (`PolyTiling`, `RegularPQ`, `gamma < pi/2`, `gamma != pi/3`, `Comm a b`, `not Comm a c`, `P = N`), `alpha != beta`  ==>  `CaseC` and no kite pair.
* `lemma62_printed_witness`: hypotheses witnessed by the 204-tile octagon (hypotheses of the new theorem are the old ones minus the two right-angle ones).
-/

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.TilePlacement Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.RG
  Erdos634.Draft.LaczFormal.Thm21

namespace Erdos634.Draft.Wk29L62Final

set_option maxHeartbeats 1600000 in
/-- **Printed Laczkovich Lemma 6.2, clause 1 (alpha != beta: no kites at all)**, in exactly the printed context: no extra hypothesis. -/
theorem lemma62_alpha_ne_beta_printed {N M : ℕ} [NeZero M] (T : PolyTiling N M) (hreg : RegularPQ T.C)
    (h1 : angleAt T.C.model 2 < Real.pi / 2) (h3 : angleAt T.C.model 2 ≠ Real.pi / 3)
    (hab : Comm (slen T.C 0) (slen T.C 1)) (hac : ¬ Comm (slen T.C 0) (slen T.C 2))
    (hP : ∀ j : Fin M, T.P.angle j = angleAt T.C.model 0 + angleAt T.C.model 1)
    (hαβ : angleAt T.C.model 0 ≠ angleAt T.C.model 1) :
    ∃ idx : Fin N → Equiv.Perm (Fin 3), CaseC T.C idx ∧ ∀ X Y : Plane, ¬ GKite T.C idx X Y := by
  classical
  obtain ⟨idx, hA, hcnt⟩ := hreg
  haveI : HasFansC T.C.toRegionDissection := hasFansC_poly _ T.P T.region_eq
  have h1' := idx_dist_of_angle T.C idx hA
  have h3' := notComb_c_of_comm (slen_pos T.C 2) hab hac
  have h2' : ∀ X, cnt T.C idx X 0 = cnt T.C idx X 1 := fun X => hcnt X
  have hC : CaseC T.C idx := ⟨h1', hA, h2', h3'⟩
  refine ⟨idx, hC, ?_⟩
  rcases lemma61_core T.C T.P T.region_eq idx hC h1 h3 with hP' | ⟨-, a, ha1, -, -⟩
  · have hcor := corners_of_cntP0 T.C T.P T.region_eq idx hC h1 hP'
    have hMγ := (corner_angles_gamma T.C T.P T.region_eq idx hC h1 h3 hcor).2
    have hAng : AngGen (fun l => T.C.model.angleAt l) :=
      (angGen'_of_IIc T.C hMγ h1 h3 hab hac).toAngGen hαβ
    exact Erdos634.Draft.Wk27L62NoKite.no_gkite_of_angGen T idx hC h1 h3 hab hac hAng hcor
  · exfalso
    have h2 := hP (a + 1)
    have ha1' : T.P.angle (a + 1) = angleAt T.C.model 2 := ha1
    rw [ha1'] at h2
    have hs := Erdos634.Draft.Wk27L62NoKite.sum_angles T.C
    have hpi := Real.pi_pos
    linarith

/-- the hypotheses of `lemma62_alpha_ne_beta_printed` are satisfied by the 204-tile octagon; the conclusion is obtained. -/
theorem lemma62_printed_witness : ∃ T : PolyTiling 204 8, RegularPQ T.C ∧ angleAt T.C.model 2 < Real.pi / 2 ∧ angleAt T.C.model 2 ≠ Real.pi / 3 ∧
    Comm (slen T.C 0) (slen T.C 1) ∧ ¬ Comm (slen T.C 0) (slen T.C 2) ∧
    (∀ j : Fin 8, T.P.angle j = angleAt T.C.model 0 + angleAt T.C.model 1) ∧
    angleAt T.C.model 0 ≠ angleAt T.C.model 1 ∧
    ∃ idx : Fin 204 → Equiv.Perm (Fin 3), CaseC T.C idx ∧ ∀ X Y : Plane, ¬ GKite T.C idx X Y := by
  obtain ⟨h1, h3, hab, hac⟩ := Erdos634.Draft.LaczFormal.GenWit.genTiling_excluded4
  obtain ⟨k, -, -, -, hP, -⟩ := Erdos634.Draft.LaczFormal.GenWit.genDiss_concl5
  have G := Erdos634.Draft.LaczFormal.GenWit.genTiling_angGen
  exact ⟨Erdos634.Draft.LaczFormal.GenWit.genTiling, Erdos634.Draft.LaczFormal.GenWit.genTiling_regular, h1, h3, hab, hac, hP,
    G.ne01,
    lemma62_alpha_ne_beta_printed _ Erdos634.Draft.LaczFormal.GenWit.genTiling_regular h1 h3 hab hac hP G.ne01⟩

end Erdos634.Draft.Wk29L62Final

#print axioms Erdos634.Draft.Wk29L62Final.lemma62_alpha_ne_beta_printed
#print axioms Erdos634.Draft.Wk29L62Final.lemma62_printed_witness
