import Mathlib

/-!
# Beeson-Laczkovich-Zhang, "Solution of Erdos Problem 633" (arXiv 2604.03609 v3): Prop 9, Lemma 12, angle bookkeeping of Prop 14

NOTE, UNAUDITED.  Credit: Beeson, Laczkovich, Zhang (2604.03609), Laczkovich (1995, Thm 4.1, quoted here only as a HYPOTHESIS), Beeson-Rosu,
Paliy, Herdt.  Formalization debt, not progress on the /goal outcomes.

* `prop9`: Prop 9 in full from the law of sines (hypotheses: positive angles with `3 alpha + 2 beta = pi`, and the law of sines for the sides).
* `lemma12`: Lemma 12 as pure angle bookkeeping from the shape list of Thm 11 (Laczkovich Thm 4.1 corollary, a HYPOTHESIS here, not proved).
  The non-isosceles hypothesis is not used by this step.  Witness `lemma12_hyp_143`: the hypothesis holds for the tiling of (39,49,55) by (3,5,7)
  (angles `2a, 2b, a+b`, `a = arccos(13/14)`), conclusion case `C = pi/3`.
* `prop14_group2`: the Group 2 half of Prop 14 (angle bookkeeping only; the `Thm 8` commensurability step and the tangent formulas are NOT
  formalized): with `alpha + beta = pi/3` and `alpha/pi` irrational, the angle `pi/3` of T must be `alpha + beta`, and `{A,B}` is `{alpha, alpha+2beta}`
  or `{2alpha, 2beta}`.
* `prop14_group1_false`: Case 1 of the proof of Prop 14: `3 alpha + 2 beta = pi`, `alpha/pi` irrational, `pi/3 in {alpha, 2alpha, beta, 2beta, alpha+beta}`
  is impossible.  This is an exclusion (conclusion `False`); its hypotheses are contradictory by design.
-/

open Real

namespace Erdos634.Draft.BeesonOther633B

/-- Proposition 9: `3 alpha + 2 beta = pi`; sides `a, b, c` opposite `alpha, beta, gamma = pi - alpha - beta` (law of sines).
Commensurable sides (`a/c, b/c` rational) iff `sin (alpha/2)` rational. -/
theorem prop9 {α β a b c : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : 0 < c) (hrel : 3 * α + 2 * β = π)
    (hsa : a * sin (π - α - β) = c * sin α) (hsb : b * sin (π - α - β) = c * sin β) :
    ((∃ q : ℚ, a / c = q) ∧ (∃ q : ℚ, b / c = q)) ↔ ∃ q : ℚ, sin (α / 2) = q := by
  set t := α / 2 with ht
  have hα2 : α = 2 * t := by rw [ht]; ring
  have hβ2 : β = π / 2 - 3 * t := by rw [ht]; linarith
  have htpos : 0 < t := by rw [ht]; linarith
  have htlt : t < π / 6 := by rw [ht]; linarith
  have hcos : 0 < cos t := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> nlinarith [Real.pi_pos]
  have hg : sin (π - α - β) = cos t := by
    have : π - α - β = π / 2 + t := by rw [hα2, hβ2]; ring
    rw [this, add_comm, Real.sin_add_pi_div_two]
  have hb3 : sin β = 4 * cos t ^ 3 - 3 * cos t := by
    rw [hβ2, Real.sin_pi_div_two_sub, Real.cos_three_mul]
  have hsin : sin α = 2 * sin t * cos t := by rw [hα2, Real.sin_two_mul]
  have e1 : a / c = 2 * sin t := by
    rw [hg, hsin] at hsa
    field_simp
    nlinarith [hsa, hcos]
  have e2 : b / c = 1 - 4 * sin t ^ 2 := by
    rw [hg, hb3] at hsb
    have h' : b * cos t = c * (4 * cos t ^ 3 - 3 * cos t) := hsb
    have hsc : sin t ^ 2 + cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
    have : b = c * (4 * cos t ^ 2 - 3) := by
      apply mul_right_cancel₀ hcos.ne'
      nlinarith [h']
    field_simp
    nlinarith [this, hsc]
  constructor
  · rintro ⟨⟨q, hq⟩, _⟩
    refine ⟨q / 2, ?_⟩
    push_cast
    linarith [e1, hq]
  · rintro ⟨q, hq⟩
    refine ⟨⟨2 * q, ?_⟩, ⟨1 - 4 * q ^ 2, ?_⟩⟩
    · rw [e1, hq]; push_cast; ring
    · rw [e2, hq]; push_cast; ring

/-- Witness for the hypotheses of `prop9`: the tile (2,3,4) has `3 alpha + 2 beta = pi` with `sin (alpha/2) = 1/4`; here the abstract form:
any `t` in `(0, pi/6)`, `alpha = 2t`, `beta = pi/2 - 3t`, with sides `a = 2 sin t, b = 1 - 4 sin^2 t, c = 1` satisfies the law of sines hypotheses. -/
example : ∃ α β a b c : ℝ, 0 < α ∧ 0 < β ∧ 0 < c ∧ 3 * α + 2 * β = π ∧
    a * sin (π - α - β) = c * sin α ∧ b * sin (π - α - β) = c * sin β := by
  refine ⟨2 * (π / 12), π / 2 - 3 * (π / 12), 2 * sin (π / 12), 1 - 4 * sin (π / 12) ^ 2, 1, ?_, ?_, one_pos, ?_, ?_, ?_⟩
  · linarith [Real.pi_pos]
  · linarith [Real.pi_pos]
  · ring
  · have : π - 2 * (π / 12) - (π / 2 - 3 * (π / 12)) = π / 2 + π / 12 := by ring
    rw [this, add_comm, Real.sin_add_pi_div_two, Real.sin_two_mul]; ring
  · have : π - 2 * (π / 12) - (π / 2 - 3 * (π / 12)) = π / 2 + π / 12 := by ring
    rw [this, add_comm, Real.sin_add_pi_div_two, Real.sin_pi_div_two_sub, Real.cos_three_mul]
    have hsc := Real.sin_sq_add_cos_sq (π / 12)
    have : cos (π / 12) ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne'
    have hs2 : sin (π / 12) ^ 2 = 1 - cos (π / 12) ^ 2 := by linarith
    rw [hs2]; ring

/-- Shapes of Thm 11 (Laczkovich Thm 4.1 corollary), non-reptile cases, as lists of the angles of T. -/
def Thm11Shapes (α β : ℝ) (T : List ℝ) : Prop :=
  (3 * α + 2 * β = π ∧ (T.Perm [α, 2 * α, 2 * β] ∨ T.Perm [2 * α, β, α + β])) ∨
  (3 * α + 3 * β = π ∧ (T.Perm [α, 2 * α, 3 * β] ∨ T.Perm [α, 2 * β, 2 * α + β] ∨
    T.Perm [α, α + β, α + 2 * β] ∨ T.Perm [2 * α, 2 * β, α + β]))

/-- Lemma 12 (bookkeeping): from the shape list, some ordering `(A', B', C')` of the angles of T satisfies one of the four relations. -/
theorem lemma12 {α β A B C : ℝ} (h : Thm11Shapes α β [A, B, C]) :
    ∃ A' B' C' : ℝ, [A', B', C'].Perm [A, B, C] ∧
      (C' = π / 3 ∨ B' = 2 * A' ∨ C' = A' / 2 + B' ∨ C' = 2 * A' + B' / 2) := by
  rcases h with ⟨_, h | h⟩ | ⟨h3, h | h | h | h⟩
  · exact ⟨_, _, _, h.symm, Or.inr (Or.inl rfl)⟩
  · exact ⟨_, _, _, h.symm, Or.inr (Or.inr (Or.inl (by ring)))⟩
  · exact ⟨_, _, _, h.symm, Or.inr (Or.inl rfl)⟩
  · exact ⟨_, _, _, h.symm, Or.inr (Or.inr (Or.inr (by ring)))⟩
  · refine ⟨α + 2 * β, α, α + β, ?_, Or.inl (by linarith)⟩
    exact (List.Perm.swap _ _ _ |>.trans (List.Perm.cons _ (List.Perm.swap _ _ _))).trans h.symm |>.symm.symm
  · exact ⟨_, _, _, h.symm, Or.inl (by linarith)⟩

/-- Witness: the hypothesis of `lemma12` holds for the 143-tiling: `T = (39,49,55)` has angles `(2a, 2b, a+b)`, `a = arccos (13/14)`, `a + b = pi/3`. -/
theorem lemma12_hyp_143 : ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ α = arccos (13 / 14) ∧
    Thm11Shapes α β [2 * α, 2 * β, α + β] := by
  have hpos : 0 < arccos (13 / 14 : ℝ) := Real.arccos_pos.mpr (by norm_num)
  have hlt : arccos (13 / 14 : ℝ) < π / 3 := by
    have : arccos (1 / 2 : ℝ) = π / 3 := by
      rw [← Real.cos_pi_div_three, Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    rw [← this]
    exact Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
  refine ⟨arccos (13 / 14), π / 3 - arccos (13 / 14), hpos, by linarith, rfl, Or.inr ⟨by ring, Or.inr (Or.inr (Or.inr (List.Perm.refl _)))⟩⟩

/-- Group 2 half of Prop 14, angle bookkeeping only. -/
theorem prop14_group2 {α β A B : ℝ} (hs : α + β = π / 3) (hirr : ¬ ∃ q : ℚ, α = q * π)
    (h : [A, B, π / 3].Perm [α, 2 * α, 3 * β] ∨ [A, B, π / 3].Perm [α, 2 * β, 2 * α + β] ∨
      [A, B, π / 3].Perm [α, α + β, α + 2 * β] ∨ [A, B, π / 3].Perm [2 * α, 2 * β, α + β]) :
    [A, B].Perm [α, α + 2 * β] ∨ [A, B].Perm [2 * α, 2 * β] := by
  have key : ∀ {x y c : ℝ}, [A, B, c].Perm [x, y, c] → [A, B].Perm [x, y] := fun {x y c} h =>
    (List.perm_append_right_iff [c]).mp h
  have rat : ∀ q : ℚ, α = q * π → False := fun q hq => hirr ⟨q, hq⟩
  have hb : β = π / 3 - α := by linarith
  have hs' : π / 3 = α + β := hs.symm
  rcases h with h | h | h | h
  · exfalso
    have hm : π / 3 ∈ [α, 2 * α, 3 * β] := h.subset (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm | hm
    · exact rat (1 / 3) (by push_cast; linarith)
    · exact rat (1 / 6) (by push_cast; linarith)
    · exact rat (2 / 9) (by push_cast; linarith)
  · exfalso
    have hm : π / 3 ∈ [α, 2 * β, 2 * α + β] := h.subset (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm | hm
    · exact rat (1 / 3) (by push_cast; linarith)
    · exact rat (1 / 6) (by push_cast; linarith)
    · exact rat 0 (by push_cast; linarith)
  · have hm : π / 3 ∈ [α, α + β, α + 2 * β] := h.subset (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm | hm
    · exact (rat (1 / 3) (by push_cast; linarith)).elim
    · left
      have h' : [A, B, α + β].Perm [α, α + β, α + 2 * β] := by rw [hs'] at h; exact h
      exact key (h'.trans ((List.Perm.cons α (List.Perm.swap _ _ _))))
    · exact (rat (1 / 3) (by push_cast; linarith)).elim
  · have hm : π / 3 ∈ [2 * α, 2 * β, α + β] := h.subset (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm | hm
    · exact (rat (1 / 6) (by push_cast; linarith)).elim
    · exact (rat (1 / 6) (by push_cast; linarith)).elim
    · right
      have h' : [A, B, α + β].Perm [2 * α, 2 * β, α + β] := by rw [hs'] at h; exact h
      exact key h'

/-- Case 1 of Prop 14: Group 1 (`3 alpha + 2 beta = pi`) is incompatible with `pi/3 in {alpha, 2alpha, beta, 2beta, alpha+beta}` when
`alpha/pi` is irrational. -/
theorem prop14_group1_false {α β : ℝ} (hrel : 3 * α + 2 * β = π) (hirr : ¬ ∃ q : ℚ, α = q * π)
    (h : π / 3 = α ∨ π / 3 = 2 * α ∨ π / 3 = β ∨ π / 3 = 2 * β ∨ π / 3 = α + β) : False := by
  have rat : ∀ q : ℚ, α = q * π → False := fun q hq => hirr ⟨q, hq⟩
  rcases h with h | h | h | h | h
  · exact rat (1 / 3) (by push_cast; linarith)
  · exact rat (1 / 6) (by push_cast; linarith)
  · exact rat (1 / 9) (by push_cast; linarith)
  · exact rat (2 / 9) (by push_cast; linarith)
  · exact rat (1 / 3) (by push_cast; linarith)

#print axioms prop9
#print axioms lemma12
#print axioms lemma12_hyp_143
#print axioms prop14_group2
#print axioms prop14_group1_false

end Erdos634.Draft.BeesonOther633B
