import Mathlib
import Erdos634.Draft.BRPFD

/-!
# BRPF D witness: the hypotheses of `BRPFD.lemma40` hold, with a negative control

NOTE, UNAUDITED.  Credit: Beeson-Rosu (Lemma 40), Beeson, Laczkovich, Bonfioli, Zhang, Paliy, Herdt.  Formalization debt, not progress on the /goal outcomes.

The isosceles-beta triangle of the 44-tiling scaled by `1/8`: `A = (0,0)`, `C = (22,0)`, `B = (11, sqrt 135)` (`|AB| = |CB| = 16`), tile `(a,b,c) = (2,3,4)` (`k = 2`, `m = 1`, `j = 2`), `E = (8,0)`.
`alpha := angle ABE`, `beta := angle CAB`, `gamma := pi - alpha - beta`; `cos alpha = 7/8`, `cos beta = 11/16`, hence `3 alpha + 2 beta = pi`.
Negative control: `E' = (11,0)` (the foot of the altitude, not a trisector point) has `angle ABE' != alpha`.
-/

open EuclideanGeometry

namespace Erdos634.Draft.BRPFD

noncomputable section

abbrev P2 := Erdos634.Geometry.Plane

def pA : P2 := !₂[(0 : ℝ), 0]
def pC : P2 := !₂[(22 : ℝ), 0]
def pB : P2 := !₂[(11 : ℝ), Real.sqrt 135]
def pE : P2 := !₂[(8 : ℝ), 0]
def pE' : P2 := !₂[(11 : ℝ), 0]

theorem dist_coord (p q : P2) : dist p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

theorem s135 : Real.sqrt 135 ^ 2 = 135 := Real.sq_sqrt (by norm_num)

theorem dAB : dist pA pB = 16 := by
  rw [dist_coord]; simp [pA, pB]
  rw [show (11 : ℝ) ^ 2 + 135 = 16 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

theorem dCB : dist pC pB = 16 := by
  rw [dist_coord]; simp [pC, pB]
  rw [show (22 - 11 : ℝ) ^ 2 + 135 = 16 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

theorem dAC : dist pA pC = 22 := by
  rw [dist_coord]; simp [pA, pC]

theorem dAE : dist pA pE = 8 := by
  rw [dist_coord]; simp [pA, pE]

theorem dEB : dist pE pB = 12 := by
  rw [dist_coord]; simp [pE, pB]
  rw [show (8 - 11 : ℝ) ^ 2 + 135 = 12 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

theorem sbtw_AEC : Sbtw ℝ pA pE pC := by
  refine ⟨⟨4 / 11, ⟨by norm_num, by norm_num⟩, ?_⟩, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [AffineMap.lineMap_apply, pA, pC, pE] <;> norm_num
  · intro h; have := congrArg (fun p : P2 => p 0) h; simp [pA, pE] at this
  · intro h; have := congrArg (fun p : P2 => p 0) h; simp [pC, pE] at this


theorem hyps_witness : ∃ (A B C E : P2) (α β γ : ℝ), 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = Real.pi ∧
    3 * α + 2 * β = Real.pi ∧
    (2 : ℝ) * Real.sin γ = 4 * Real.sin α ∧ (3 : ℝ) * Real.sin γ = 4 * Real.sin β ∧
    dist A B = 2 * ((2 : ℕ) : ℝ) * 4 ∧ dist C B = 2 * ((2 : ℕ) : ℝ) * 4 ∧
    ∠ C A B = β ∧ Sbtw ℝ A E C ∧ ∠ A B E = α := by
  obtain ⟨α, hα⟩ : ∃ α, α = ∠ pA pB pE := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = ∠ pC pA pB := ⟨_, rfl⟩
  have dBE : dist pB pE = 12 := by rw [dist_comm]; exact dEB
  have hcosα : Real.cos α = 7 / 8 := by
    have := law_cos pA pB pE
    rw [dAE, dAB, dEB, ← hα] at this
    nlinarith
  have hcosβ : Real.cos β = 11 / 16 := by
    have := law_cos pC pA pB
    rw [dCB, dist_comm pC pA, dAC, dist_comm pB pA, dAB, ← hβ] at this
    nlinarith
  have hpi := Real.pi_pos
  have hα0 : 0 < α := by
    have h0 := EuclideanGeometry.angle_nonneg pA pB pE
    rw [← hα] at h0
    rcases h0.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h] at hcosα; norm_num at hcosα
  have hβ0 : 0 < β := by
    have h0 := EuclideanGeometry.angle_nonneg pC pA pB
    rw [← hβ] at h0
    rcases h0.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h] at hcosβ; norm_num at hcosβ
  have hαle : α ≤ Real.pi := by rw [hα]; exact EuclideanGeometry.angle_le_pi _ _ _
  have hβle : β ≤ Real.pi := by rw [hβ]; exact EuclideanGeometry.angle_le_pi _ _ _
  have hαlt : α < Real.pi / 3 := by
    by_contra h; push_neg at h
    have := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hαle h
    rw [Real.cos_pi_div_three, hcosα] at this; norm_num at this
  have hβlt : β < Real.pi / 2 := by
    by_contra h; push_neg at h
    have := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hβle h
    rw [Real.cos_pi_div_two, hcosβ] at this; norm_num at this
  have h3 : 3 * α + 2 * β = Real.pi := by
    have c3 : Real.cos (3 * α) = 7 / 128 := by
      rw [Real.cos_three_mul, hcosα]; norm_num
    have c2 : Real.cos (Real.pi - 2 * β) = 7 / 128 := by
      rw [Real.cos_pi_sub, Real.cos_two_mul, hcosβ]; norm_num
    have := Real.injOn_cos ⟨by positivity, by linarith⟩ ⟨by linarith, by linarith⟩ (c3.trans c2.symm)
    linarith
  have hE := sbtw_AEC
  have hBAE : ∠ pE pA pB = β := by
    rw [hβ, angle_comm, hE.angle_eq_right pB, angle_comm]
  have hBAE' := hBAE
  have hsum := angle_add_angle_add_angle_eq_pi pE (show pB ≠ pA from fun h => by
    have := dAB; rw [h, dist_self] at this; norm_num at this)
  rw [angle_comm pB pE pA, ← hα, hBAE'] at hsum
  set γ := Real.pi - α - β with hγ
  have hγ0 : 0 < γ := by rw [hγ]; linarith
  have l1 := law_sin pA pB pE
  have l2 := law_sin pB pE pA
  rw [← hα, hBAE, dBE, dist_comm pE pA, dAE] at l1
  have hsinγ : Real.sin (∠ pB pE pA) = Real.sin γ := by
    have : ∠ pB pE pA = γ := by rw [hγ]; rw [angle_comm] at hsum; linarith
    rw [this]
  rw [hsinγ, ← hα, dAB, dist_comm pE pA, dAE] at l2
  refine ⟨pA, pB, pC, pE, α, β, γ, hα0, hβ0, hγ0, by rw [hγ]; ring, h3, ?_, ?_, ?_, ?_, hβ.symm, hE, hα.symm⟩
  · nlinarith [l2]
  · nlinarith [l1, l2]
  · rw [dAB]; norm_num
  · rw [dCB]; norm_num


theorem lemma40_applied : ∃ (A B C E : P2), dist A E = 8 ∧ dist B E = 12 ∧ dist E C = 14 ∧ dist A C = 22 := by
  obtain ⟨A, B, C, E, α, β, γ, hα, hβ, hγ, hs, h3, la, lb, hAB, hCB, hA, hE, hABE⟩ := hyps_witness
  obtain ⟨h1, h2, -, -, -, h4, -, h5⟩ := lemma40 (k := 2) (m := 1) (a := 2) (b := 3) (c := 4) (j := 2) hα hβ hγ hs h3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) la lb (by norm_num) hAB hCB hA hE hABE
  refine ⟨A, B, C, E, ?_, ?_, ?_, ?_⟩ <;> norm_num at * <;> linarith

/-- negative control: `E' = (11,0)` (foot of the altitude) is not a trisector point: no angles make the hypotheses of `lemma40` hold for it. -/
theorem lemma40_neg_control : ¬ ∃ (α β γ : ℝ), 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = Real.pi ∧ 3 * α + 2 * β = Real.pi ∧
    (2 : ℝ) * Real.sin γ = 4 * Real.sin α ∧ (3 : ℝ) * Real.sin γ = 4 * Real.sin β ∧
    dist pA pB = 2 * ((2 : ℕ) : ℝ) * 4 ∧ dist pC pB = 2 * ((2 : ℕ) : ℝ) * 4 ∧
    ∠ pC pA pB = β ∧ Sbtw ℝ pA pE' pC ∧ ∠ pA pB pE' = α := by
  rintro ⟨α, β, γ, hα, hβ, hγ, hs, h3, la, lb, hAB, hCB, hA, hE, hABE⟩
  obtain ⟨h1, -⟩ := lemma40 (k := 2) (m := 1) (a := 2) (b := 3) (c := 4) (j := 2) hα hβ hγ hs h3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) la lb (by norm_num) hAB hCB hA hE hABE
  have : dist pA pE' = 11 := by
    rw [dist_coord]; simp [pA, pE']
  rw [this] at h1; norm_num at h1

end

end Erdos634.Draft.BRPFD

#print axioms Erdos634.Draft.BRPFD.hyps_witness
#print axioms Erdos634.Draft.BRPFD.lemma40_applied
#print axioms Erdos634.Draft.BRPFD.lemma40_neg_control
