import Mathlib
import Erdos634.Draft.SideRunGLattice
import Erdos634.Draft.BRPFW4Atoms

/-!
# BRPF W4, session S1/S3 (C2/C4 port test): lattice helpers for the paper's tile, ported mechanically from `ThmDRowFarLat`

NOTE, UNAUDITED.  Credit: Michael Beeson and Rosu (Lemmas 32-34), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.  Formalization debt.

PORT TEST (decides the C4 question): `ThmDRowFarLat.onL_eq_lp`, `lp_snd_eq`, `dist_diag` for the gamma = 2alpha lattice `lpT u v` are re-proved for the paper's lattice `lpG e f` (= `SideRunG`, which
already has the whole lattice layer `SideRunGLattice`): `onL_eqG`, `lp_snd_eqG`, `dist_diagG` (a diagonal step has length `|d| * a`, `a = e f`).
-/

open scoped Classical
open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.SideRunG Erdos634.Draft.SideRun Erdos634.MarchInduction

namespace Erdos634.Draft.BRPFW4

section lat
variable {e f : ℝ}

theorem lp_snd_eqG {ε x ξ η : ℝ} : (lpG e f ε x ξ η) 1 = η * hhG e f := by
  unfold lpG; rw [mkPt_one]

theorem onL_eqG {ε x s : ℝ} (he : 0 < e) (hef : e < f) (hε : ε ^ 2 = 1) {z : Plane}
    (hz : GSG e f ε z = -lvG e f ε x s) :
    z = lpG e f ε x (s - z 1 / hhG e f) (z 1 / hhG e f) := by
  have hh := hhG_pos he hef
  unfold GSG lvG at hz
  rw [Erdos634.Draft.SideRun.lin_apply] at hz
  apply plane_ext
  · unfold lpG
    rw [mkPt_zero]
    have e1 : z 1 / hhG e f * hhG e f = z 1 := by field_simp
    have key : ε * hhG e f * z 0 = ε * hhG e f * x + (f ^ 2) * hhG e f * s - uuG e f * z 1 := by linarith
    have hε' : ε * ε = 1 := by nlinarith [hε]
    have : z 0 = ε * (ε * hhG e f * x + (f ^ 2) * hhG e f * s - uuG e f * z 1) / hhG e f := by
      field_simp
      linear_combination (hhG e f * z 0) * (-hε') + ε * key
    rw [this]
    field_simp
    linear_combination (hhG e f * x) * hε'
  · unfold lpG
    rw [mkPt_one]
    field_simp

theorem dist_diagG {ε x : ℝ} (he : 0 < e) (hef : e < f) (hε : ε ^ 2 = 1) (s η η' : ℝ) :
    dist (lpG e f ε x (s - η) η) (lpG e f ε x (s - η') η') = |η - η'| * (e * f) := by
  refine dist_lpG he hef hε (mul_nonneg (abs_nonneg _) (mul_nonneg he.le (he.trans hef).le)) ?_
  have h2 : (|η - η'| * (e * f)) ^ 2 = (η - η') ^ 2 * (e * f) ^ 2 := by rw [mul_pow, sq_abs]
  unfold QfG
  rw [h2]
  ring

/-- the diagonal point at height `eta` between two diagonal points -/
theorem lp_diag_mem_segG {ε x s η₁ η₂ η : ℝ} (h12 : η₁ ≠ η₂) (hη : min η₁ η₂ ≤ η) (hη' : η ≤ max η₁ η₂) :
    lpG e f ε x (s - η) η ∈ segment ℝ (lpG e f ε x (s - η₁) η₁) (lpG e f ε x (s - η₂) η₂) := by
  have hd : η₂ - η₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h12)
  have hτ : 0 ≤ (η - η₁) / (η₂ - η₁) ∧ (η - η₁) / (η₂ - η₁) ≤ 1 := by
    rcases lt_or_gt_of_ne h12 with h | h
    · rw [min_eq_left h.le] at hη
      rw [max_eq_right h.le] at hη'
      have hpos : 0 < η₂ - η₁ := by linarith
      exact ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).mpr (by linarith)⟩
    · rw [min_eq_right h.le] at hη
      rw [max_eq_left h.le] at hη'
      have hneg : η₂ - η₁ < 0 := by linarith
      exact ⟨div_nonneg_of_nonpos (by linarith) hneg.le, (div_le_one_of_neg hneg).mpr (by linarith)⟩
  have h := lp_mem_segG (e := e) (f := f) (ε := ε) (x := x) (ξ := s - η₁) (η := η₁) (ξ' := s - η₂) (η' := η₂)
    (τ := (η - η₁) / (η₂ - η₁)) hτ.1 hτ.2
  have e1 : s - η₁ + (η - η₁) / (η₂ - η₁) * (s - η₂ - (s - η₁)) = s - η := by
    field_simp; ring
  have e2 : η₁ + (η - η₁) / (η₂ - η₁) * (η₂ - η₁) = η := by field_simp; ring
  rw [e1, e2] at h; exact h

/-- conversely every point of a diagonal segment is a diagonal point at an intermediate height -/
theorem diag_seg_paramG {ε x s η₁ η₂ : ℝ} {y : Plane}
    (hy : y ∈ segment ℝ (lpG e f ε x (s - η₁) η₁) (lpG e f ε x (s - η₂) η₂)) :
    ∃ η, min η₁ η₂ ≤ η ∧ η ≤ max η₁ η₂ ∧ y = lpG e f ε x (s - η) η := by
  obtain ⟨τ, h0, h1, rfl⟩ := lp_seg_paramG hy
  refine ⟨η₁ + τ * (η₂ - η₁), ?_, ?_, lpG_congr (by ring) rfl⟩
  · rcases le_total η₁ η₂ with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith
  · rcases le_total η₁ η₂ with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith

end lat

end Erdos634.Draft.BRPFW4
