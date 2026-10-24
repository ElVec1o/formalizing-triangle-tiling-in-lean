-- Draft/LaczFormalDCG19Ear88.lean -- H2 (diagonal, part 5): `diag_G3` (open-diagonal points have a ball inside loopRegion P) and `diag_dissection_phi` (the diagonal gluing keeps 2π ≤ PHI).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4; DCG 48 (2012), Sect. 6), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear87
import Erdos634.Draft.LaczFormalDCG19Ear82

open scoped Classical
open MeasureTheory Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.Draft.LaczFormal.RG
open Erdos634.Draft.LaczFormal4
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)

namespace Erdos634.Draft.LaczFormal4E

section
variable {m : ℕ} {P : SimpleLoop (m + 3)} {t : ℕ} (H : SplitHyp P t) (r : ℕ) (hr : t + r = m + 3)
  (hlex : ∀ j : ℕ, j < m + 3 → (VNL P 0) 0 < (VNL P j) 0 ∨ ((VNL P 0) 0 = (VNL P j) 0 ∧ (VNL P 0) 1 ≤ (VNL P j) 1))
include H hr hlex

theorem diag_G3 (X : Plane) (hXd : X ∈ segment ℝ (VNL P 0) (VNL P t)) (h1 : X ≠ VNL P 0) (h2 : X ≠ VNL P t) :
    ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball X ρ ⊆ loopRegion P := by
  have ht1 := H.ht1
  have ht2 := H.ht2
  have W1 := windP1_01 H hlex
  have W2 := windP2_01 H r hr hlex
  have WP := windP_P_01 P H.hm H.hA hlex
  have hXE : X ∉ edgeSetP P.v := fun h => by
    rcases d_inter_edgeP H r hr X hXd h with h' | h'
    · exact h1 h'
    · exact h2 h'
  obtain ⟨ε, hε, hlc⟩ := windP_locConst P.v X hXE
  -- the closing edge of P1
  have hi0 : (⟨t, by omega⟩ : Fin (t + 1)).val = t := rfl
  set i0 : Fin (t + 1) := ⟨t, by omega⟩ with hi0def
  have hv1 : ∀ j : Fin (t + 1), (P1 H).v j = VNL P j.val := fun j => by
    show f1 P t j.val = _; exact f1_lt P t j.val (by have := j.isLt; omega)
  have hsucc : (i0 + 1).val = 0 := by rw [fin_val_add_one (by omega), hi0, Nat.mod_self]
  have ea : (P1 H).v i0 = VNL P t := by rw [hv1]
  have eb : (P1 H).v (i0 + 1) = VNL P 0 := by
    show f1 P t (i0 + 1).val = _; rw [hsucc]; exact f1_lt P t 0 (by omega)
  have hne : (P1 H).v (i0 + 1) ≠ (P1 H).v i0 := by
    rw [ea, eb]; intro h
    have := VNL_inj P H.hm 0 t (by omega) (by omega) h; omega
  have hXs : X ∈ segment ℝ ((P1 H).v i0) ((P1 H).v (i0 + 1)) := by
    rw [ea, eb, segment_symm]; exact hXd
  have hother : ∀ j, j ≠ i0 → X ∉ segment ℝ ((P1 H).v j) ((P1 H).v (j + 1)) := by
    intro j hj hmem
    have hjt : j.val < t := by
      have := j.isLt
      rcases lt_or_eq_of_le (show j.val ≤ t by omega) with h | h
      · exact h
      · exact absurd (Fin.ext h) hj
    have hj1 : (j + 1).val = j.val + 1 := by
      rw [fin_val_add_one (by omega)]; exact Nat.mod_eq_of_lt (by omega)
    have : (P1 H).v (j + 1) = VNL P (j.val + 1) := by
      show f1 P t (j + 1).val = _; rw [hj1]; exact f1_lt P t _ (by omega)
    rw [hv1, this] at hmem
    exact hXE ((edgeP_mem P X).mpr ⟨j.val, by omega, hmem⟩)
  obtain ⟨y, hyd, hyE, hyW⟩ := exists_inside_near (P1 H) W1 i0 hne X hXs (by rw [ea]; exact h2) (by rw [eb]; exact h1) hother ε hε
  obtain ⟨hyEP, hyWP⟩ := hlc y hyd
  have hyd' : y ∉ segment ℝ (VNL P 0) (VNL P t) := fun h => hyE (dsplit_d1 H r hr y h).1
  have hyN : y ∉ edgeSetP P.v ∪ segment ℝ (VNL P 0) (VNL P t) := fun h => by
    rcases h with h | h; exact hyEP h; exact hyd' h
  have hy2 : y ∉ edgeSetP (P2 H r hr).v := fun h => hyN (dsplit_e2 H r hr y h)
  have hs := windP_split H r hr y hyd'
  have hX1 : windP P.v X = 1 := by
    rw [← hyWP, hs, hyW]
    rcases W2 y hy2 with h | h
    · rw [h]; norm_num
    · exfalso
      rcases WP y hyEP with h' | h'
      · rw [hyW, h] at hs; rw [hs] at h'; norm_num at h'
      · rw [hyW, h] at hs; rw [hs] at h'; norm_num at h'
  refine ⟨ε, hε, fun z hz => ?_⟩
  unfold loopRegion
  apply subset_closure
  obtain ⟨hzE, hzW⟩ := hlc z hz
  exact ⟨hzE, by rw [hzW, hX1]; norm_num⟩

end

end Erdos634.Draft.LaczFormal4E
