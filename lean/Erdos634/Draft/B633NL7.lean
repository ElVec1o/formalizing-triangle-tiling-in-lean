import Mathlib
import Erdos634.Draft.B633EG
import Erdos634.Draft.B633NL5
import Erdos634.Draft.B633NF
import Erdos634.Draft.LaczFormalL9Wit

/-!
# B633NL7: the hypotheses of Props 26, 27, 28, 30, 31 and Theorem 32 (existence halves) INSTANTIATED on the numbers of Examples 6.1 and 6.2 (audit gap G1), and Theorem 32 (2) without the extra hypothesis `hinc` (gap G7)

NOTE, UNAUDITED.  Credit: Beeson-Laczkovich-Zhang (Examples 6.1, 6.2, Props 26-31, Thm 32), Laczkovich (DM 140 Thms 2.4, 2.5 through `LaczL35`), Beeson-Rosu, Bonfioli, Paliy, Herdt.
For each statement a triangle `T` with the prescribed angles is built (`LaczFormal.exists_tri_angles`), the hypotheses are PROVED (trigonometry of `B633NL5`), and the theorem is applied; the output is stated as an `exists`.
* Ex 6.1, `alpha = arccos(13/14)`, `T = (2 alpha, 2 beta, pi/3)`: `prop31_printed` (`sqrt 3 tan(A/4) = 1/3`), `prop26_unc` (`A < B`, `sqrt 3 tan(A/2) = 9/13`), `thm32_exist1_unc`.
* Ex 6.2, `A = 2 arcsin(1/7)`, `T = (A, 2A, pi - 3A)`: `prop27_unc` (`q = 1/7`), `prop28_unc` (`sqrt 3 tan(A/2) = 1/4`), `thm32_exist2_unc`.
* Prop 30 (no printed example): `A = 2 arctan(1/(2 sqrt 3))` (so `sqrt 3 tan(A/2) = 1/2`), `B = 2 pi/3 - 2A`, `C = A + pi/3 = 2A + B/2`.
Everything is an existence statement for a REAL dissection (inside `PrintedConcl`), with the non-square conclusion for every tiling with those angles.
-/

open Real Erdos634.Geometry Erdos634.Draft.BeesonOther633A Erdos634.Draft.B633NL5

namespace Erdos634.Draft.B633NL7

theorem tan_half_eq {x : ℝ} (h0 : 0 < x) (h1 : x < π) : tan (x / 2) = sin x / (1 + cos x) := by
  have hc : 0 < cos (x / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have e1 : cos x = 2 * cos (x / 2) ^ 2 - 1 := by
    have : x = 2 * (x / 2) := by ring
    conv_lhs => rw [this]
    exact cos_two_mul _
  have e2 : sin x = 2 * sin (x / 2) * cos (x / 2) := by
    have : x = 2 * (x / 2) := by ring
    conv_lhs => rw [this]
    exact sin_two_mul _
  rw [tan_eq_sin_div_cos, e2, e1]
  field_simp
  ring

theorem α61_lt : α61 < π / 6 := by
  by_contra h
  push Not at h
  have h1 : cos α61 ≤ cos (π / 6) := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by
    have := Real.arccos_le_pi (13 / 14 : ℝ); unfold α61; linarith [pi_pos]) h
  rw [cos_α61, Real.cos_pi_div_six] at h1
  have h3 := sq3
  nlinarith [Real.sqrt_nonneg 3]

/-! ### Example 6.1 -/

noncomputable def A61 : ℝ := 2 * α61
noncomputable def B61 : ℝ := 2 * (π / 3 - α61)

theorem tanα61 : √3 * tan α61 = 9 / 13 := by
  rw [tan_eq_sin_div_cos, sin_α61, cos_α61]
  have := sq3
  field_simp
  nlinarith

theorem tanhalf61 : √3 * tan (α61 / 2) = 1 / 3 := by
  rw [tan_half_eq α61_pos (by linarith [α61_lt, pi_pos]), sin_α61, cos_α61]
  have := sq3
  field_simp
  nlinarith

theorem A61_lt_B61 : A61 < B61 := by
  unfold A61 B61; linarith [α61_lt, pi_pos]

theorem T61 : ∃ T : Erdos634.Geometry.Tri, [A61, B61, π / 3].Perm [T.angleAt 0, T.angleAt 1, T.angleAt 2] := by
  have hα := α61_pos
  have hl := α61_lt
  have hpi := pi_pos
  obtain ⟨T, h0, h1⟩ := Erdos634.Draft.LaczFormal.exists_tri_angles (α := A61) (β := B61) (by unfold A61; linarith)
    (by unfold B61; linarith) (by unfold A61 B61; linarith)
  have h2 : T.angleAt 2 = π / 3 := by
    have := T.angleAt_sum
    have h0' : T.angleAt 0 = 2 * α61 := h0
    have h1' : T.angleAt 1 = 2 * (π / 3 - α61) := h1
    linarith
  exact ⟨T, by rw [h0, h1, h2]⟩

theorem ex61_prop31 : ∃ T : Erdos634.Geometry.Tri, [A61, B61, π / 3].Perm [T.angleAt 0, T.angleAt 1, T.angleAt 2] ∧
    Erdos634.LaczL35.PrintedConcl T (A61 / 2) (B61 / 2) (2 * π / 3) ∧
      ∀ (n : ℕ) (D : CongruentDissection n),
        [A61 / 2, B61 / 2, 2 * π / 3].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] →
        [A61, B61, π / 3].Perm [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2] → ¬ IsSquare n := by
  obtain ⟨T, hT⟩ := T61
  refine ⟨T, hT, Erdos634.Draft.B633NH.prop31_printed hT ⟨1 / 3, ?_⟩⟩
  have : A61 / 4 = α61 / 2 := by unfold A61; ring
  rw [this, tanhalf61]; norm_num

theorem ex61_prop26 : ∃ T : Erdos634.Geometry.Tri, [A61, B61, π / 3].Perm [T.angleAt 0, T.angleAt 1, T.angleAt 2] ∧
    Erdos634.LaczL35.PrintedConcl T A61 (π / 3 - A61) (2 * π / 3) ∧
      ∀ (n : ℕ) (D : CongruentDissection n),
        [A61, π / 3 - A61, 2 * π / 3].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] →
        [A61, B61, π / 3].Perm [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2] → ¬ IsSquare n := by
  obtain ⟨T, hT⟩ := T61
  refine ⟨T, hT, Erdos634.Draft.B633EG.prop26_unc hT A61_lt_B61 ⟨9 / 13, ?_⟩⟩
  have : A61 / 2 = α61 := by unfold A61; ring
  rw [this, tanα61]; norm_num

theorem ex61_exist1 : ∃ T : Erdos634.Geometry.Tri, [A61, B61, π / 3].Perm [T.angleAt 0, T.angleAt 1, T.angleAt 2] ∧
    (∃ (n : ℕ) (D : CongruentDissection n), D.target = T ∧ ¬ IsSquare n ∧
      [A61 / 2, B61 / 2, 2 * π / 3].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] ∧
      ¬ [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2]) ∧
    (∃ (n : ℕ) (D : CongruentDissection n), D.target = T ∧ ¬ IsSquare n ∧
      [A61, π / 3 - A61, 2 * π / 3].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] ∧
      ¬ [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2]) := by
  obtain ⟨T, hT⟩ := T61
  have hr4 : ∃ r : ℚ, (r : ℝ) = √3 * tan (A61 / 4) := by
    refine ⟨1 / 3, ?_⟩
    have : A61 / 4 = α61 / 2 := by unfold A61; ring
    rw [this, tanhalf61]; norm_num
  have hr2 : Cond2 A61 := by
    refine ⟨9 / 13, ?_⟩
    have : A61 / 2 = α61 := by unfold A61; ring
    rw [this, tanα61]; norm_num
  exact ⟨T, hT, Erdos634.Draft.B633EG.thm32_exist1_unc hT A61_lt_B61 hr4 hr2⟩

/-! ### Example 6.2 -/

theorem A62_pos : 0 < A62 := by
  unfold A62; have := Real.arcsin_pos.mpr (by norm_num : (0 : ℝ) < 1 / 7); linarith

theorem A62_lt : A62 < π / 3 := by
  have h : arcsin (1 / 7 : ℝ) < π / 6 := by
    by_contra hh; push Not at hh
    have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (Real.arcsin_le_pi_div_two _) hh
    rw [Real.sin_pi_div_six, Real.sin_arcsin (by norm_num) (by norm_num)] at this
    norm_num at this
  unfold A62; linarith

theorem tanhalf62 : √3 * tan (A62 / 2) = 1 / 4 := by
  rw [tan_eq_sin_div_cos, sinhalf62, coshalf62]
  have := sq3
  field_simp

theorem T62 : ∃ T : Erdos634.Geometry.Tri, [A62, 2 * A62, π - 3 * A62].Perm [T.angleAt 0, T.angleAt 1, T.angleAt 2] := by
  have hA := A62_pos
  have hl := A62_lt
  have hpi := pi_pos
  obtain ⟨T, h0, h1⟩ := Erdos634.Draft.LaczFormal.exists_tri_angles (α := A62) (β := 2 * A62) hA (by linarith) (by linarith)
  have h2 : T.angleAt 2 = π - 3 * A62 := by have := T.angleAt_sum; linarith
  exact ⟨T, by rw [h0, h1, h2]⟩

/-- **G7**: `thm32_exist2_unc` without the extra hypothesis `hinc` (derived from Niven's theorem) -/
theorem hinc_of_sin_rat {A : ℝ} (hA : 0 < A) (hl : A < π / 3) (q : ℚ) (hq : (q : ℝ) = sin (A / 2)) :
    ¬ ∃ r : ℚ, A = r * π := by
  rintro ⟨r, hr⟩
  have hcos : ∃ q' : ℚ, cos A = q' := by
    refine ⟨1 - 2 * q ^ 2, ?_⟩
    have : cos A = 1 - 2 * sin (A / 2) ^ 2 := by
      have : A = 2 * (A / 2) := by ring
      conv_lhs => rw [this]
      rw [Real.cos_two_mul, Real.cos_sq']; ring
    rw [this, ← hq]; push_cast; ring
  have h := Erdos634.Draft.B633NB.lemma23 ⟨r, hr⟩ hcos
  have h1 : cos A < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0 : ℝ)) (by linarith [pi_pos]) hA
    rwa [Real.cos_zero] at this
  have h2 : 1 / 2 < cos A := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi hA.le (by linarith [pi_pos]) hl
    rwa [Real.cos_pi_div_three] at this
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with h | h | h | h | h <;> linarith

theorem thm32_exist2_noinc {T : Erdos634.Geometry.Tri} {A : ℝ}
    (hABC : [A, 2 * A, π - 3 * A].Perm [T.angleAt 0, T.angleAt 1, T.angleAt 2])
    (q : ℚ) (hq : (q : ℝ) = sin (A / 2)) (hr2 : Cond2 A) :
    (∃ (n : ℕ) (D : CongruentDissection n), D.target = T ∧ ¬ IsSquare n ∧
      [A, π / 3 - A, 2 * π / 3].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] ∧
      ¬ [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2]) ∧
    (∃ (n : ℕ) (D : CongruentDissection n), D.target = T ∧ ¬ IsSquare n ∧
      [A, (π - 3 * A) / 2, (π + A) / 2].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] ∧
      ¬ [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2]) := by
  obtain ⟨hA, hB, hC, hs⟩ := Erdos634.Draft.B633NF.perm_facts hABC
  exact Erdos634.Draft.B633EG.thm32_exist2_unc hABC q hq hr2 (hinc_of_sin_rat hA (by linarith) q hq)

theorem ex62_all : ∃ T : Erdos634.Geometry.Tri, [A62, 2 * A62, π - 3 * A62].Perm [T.angleAt 0, T.angleAt 1, T.angleAt 2] ∧
    (Erdos634.LaczL35.PrintedConcl T A62 ((π - 3 * A62) / 2) ((π + A62) / 2) ∧
      ∀ (n : ℕ) (D : CongruentDissection n),
        [A62, (π - 3 * A62) / 2, (π + A62) / 2].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] →
        [A62, 2 * A62, π - 3 * A62].Perm [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2] → ¬ IsSquare n) ∧
    (Erdos634.LaczL35.PrintedConcl T A62 (π / 3 - A62) (2 * π / 3) ∧
      ∀ (n : ℕ) (D : CongruentDissection n),
        [A62, π / 3 - A62, 2 * π / 3].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] →
        [A62, 2 * A62, π - 3 * A62].Perm [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2] → ¬ IsSquare n) ∧
    (∃ (n : ℕ) (D : CongruentDissection n), D.target = T ∧ ¬ IsSquare n) := by
  obtain ⟨T, hT⟩ := T62
  have hq : ((1 / 7 : ℚ) : ℝ) = sin (A62 / 2) := by rw [sinhalf62]; norm_num
  have hr2 : Cond2 A62 := ⟨1 / 4, by rw [tanhalf62]; norm_num⟩
  refine ⟨T, hT, Erdos634.Draft.B633EG.prop27_unc hT (1 / 7) hq, Erdos634.Draft.B633EG.prop28_unc hT hr2, ?_⟩
  obtain ⟨⟨n, D, hDt, hns, -⟩, -⟩ := thm32_exist2_noinc hT (1 / 7) hq hr2
  exact ⟨n, D, hDt, hns⟩

/-! ### Prop 30 (no printed example): `A = 2 arctan(1/(2 sqrt 3))` -/

noncomputable def A30 : ℝ := 2 * arctan (1 / (2 * √3))

theorem tanhalf30 : √3 * tan (A30 / 2) = 1 / 2 := by
  unfold A30
  rw [show 2 * arctan (1 / (2 * √3)) / 2 = arctan (1 / (2 * √3)) by ring, Real.tan_arctan]
  have := sq3
  have h3 : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  field_simp

theorem A30_pos : 0 < A30 := by
  unfold A30
  have : 0 < arctan (1 / (2 * √3)) := Real.arctan_pos.mpr (by positivity)
  linarith

theorem A30_lt : A30 < π / 3 := by
  unfold A30
  have h3 : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  have h := sq3
  have h1 : arctan (1 / (2 * √3)) < arctan (1 / √3) :=
    Real.arctan_strictMono (by
      rw [div_lt_div_iff₀ (by positivity) h3]; nlinarith)
  have h2 : arctan (1 / √3) = π / 6 := by
    have : 1 / √3 = tan (π / 6) := by rw [Real.tan_pi_div_six]
    rw [this]
    exact Real.arctan_tan (by linarith [pi_pos]) (by linarith [pi_pos])
  linarith

theorem ex30 : ∃ T : Erdos634.Geometry.Tri, [A30, 2 * π / 3 - 2 * A30, A30 + π / 3].Perm [T.angleAt 0, T.angleAt 1, T.angleAt 2] ∧
    Erdos634.LaczL35.PrintedConcl T A30 ((2 * π / 3 - 2 * A30) / 2) (2 * π / 3) ∧
      ∀ (n : ℕ) (D : CongruentDissection n),
        [A30, (2 * π / 3 - 2 * A30) / 2, 2 * π / 3].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] →
        [A30, 2 * π / 3 - 2 * A30, A30 + π / 3].Perm [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2] → ¬ IsSquare n := by
  have hA := A30_pos
  have hl := A30_lt
  have hpi := pi_pos
  obtain ⟨T, h0, h1⟩ := Erdos634.Draft.LaczFormal.exists_tri_angles (α := A30) (β := 2 * π / 3 - 2 * A30) hA (by linarith) (by linarith)
  have h2 : T.angleAt 2 = A30 + π / 3 := by have := T.angleAt_sum; linarith
  have hT : [A30, 2 * π / 3 - 2 * A30, A30 + π / 3].Perm [T.angleAt 0, T.angleAt 1, T.angleAt 2] := by rw [h0, h1, h2]
  exact ⟨T, hT, Erdos634.Draft.B633EG.prop30_unc hT (by ring) ⟨1 / 2, by rw [tanhalf30]; norm_num⟩⟩

end Erdos634.Draft.B633NL7

#print axioms Erdos634.Draft.B633NL7.ex61_prop31
#print axioms Erdos634.Draft.B633NL7.ex61_prop26
#print axioms Erdos634.Draft.B633NL7.ex61_exist1
#print axioms Erdos634.Draft.B633NL7.ex62_all
#print axioms Erdos634.Draft.B633NL7.ex30
#print axioms Erdos634.Draft.B633NL7.thm32_exist2_noinc
