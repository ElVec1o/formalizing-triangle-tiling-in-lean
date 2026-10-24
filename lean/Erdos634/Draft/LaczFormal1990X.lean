import Mathlib
import Erdos634.Draft.LaczFormal1990V
import Erdos634.Draft.LaczFormal1990W

/-!
# Laczkovich, DCG 48 (2012), Lemma 3.9 (B4), part X: the second triple `(pi/4, pi/3, 5pi/12)`

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (DCG 48 (2012), Lemma 3.9, pp.343-345), Beeson-Zhang.
`lem39_no_rectangle_triple2`: no `CongruentRegionDissection` of `[0,1] x [0,H]` with model angles `(pi/4, pi/3, 5pi/12)` at vertices `0,1,2`.
(The side word may use the third side type `c`; it is excluded by the area equation, `L1990W.triple2_key`, with no angle bookkeeping.)
-/

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.Laczkovich.L1990N Erdos634.Laczkovich.L1990M
  Erdos634.RegionDissection Erdos634.Laczkovich.L1990S Erdos634.Laczkovich.L1990L Erdos634.Laczkovich.L1990H
  Erdos634.Draft.LaczFormal.Thm21 MeasureTheory Erdos634.CertCoord Erdos634.Laczkovich.L1990A
  Erdos634.Laczkovich.L1990C Erdos634.Laczkovich.L1990D Erdos634.Laczkovich.L1990R Erdos634.Laczkovich.L1990Q
  Erdos634.Laczkovich.L1990U Erdos634.Laczkovich.L1990T Erdos634.TriLawSin Erdos634.Laczkovich.L1990V
  Erdos634.Laczkovich.L1990W Erdos634.AreaDet Erdos634.CongruentArea

namespace Erdos634.Laczkovich.L1990X

theorem sin_five_pi_twelve : Real.sin (5 * Real.pi / 12) = Real.sqrt 2 * (Real.sqrt 3 + 1) / 4 := by
  rw [show 5 * Real.pi / 12 = Real.pi / 4 + Real.pi / 6 by ring, Real.sin_add, Real.sin_pi_div_four,
    Real.cos_pi_div_six, Real.cos_pi_div_four, Real.sin_pi_div_six]
  ring

theorem cotFieldOf_triple2 (M : Tri) (h0 : angleAt M 0 = Real.pi / 4) (h1 : angleAt M 1 = Real.pi / 3)
    (h2 : angleAt M 2 = 5 * Real.pi / 12) : cotFieldOf M = Subfield.closure {Real.sqrt 3} := by
  rw [cotFieldOf_eq M _ _ _ h0 h1 h2, cotField_pi4_pi3]

theorem exists_field_conj3 :
    ∃ (K : Subfield ℝ) (ψ : K →+* ℝ) (h3K : Real.sqrt 3 ∈ K), ψ ⟨Real.sqrt 3, h3K⟩ = -Real.sqrt 3 := by
  have hx2 : Real.sqrt 3 ^ 2 ∈ (algebraMap ℚ ℝ).fieldRange := by
    rw [Real.sq_sqrt (by norm_num)]
    exact ⟨3, by norm_num⟩
  have hx : Real.sqrt 3 ∉ (algebraMap ℚ ℝ).fieldRange := by
    rintro ⟨q, hq⟩
    exact irr_sqrt3 ⟨q, hq⟩
  obtain ⟨K, ψ, -, hxK, hψx, -⟩ := Erdos634.Draft.QuadConj.exists_conj _ (Real.sqrt 3) hx2 hx
  exact ⟨K, ψ, hxK, hψx⟩

theorem exists_psi3 (M : Tri) (h0 : angleAt M 0 = Real.pi / 4) (h1 : angleAt M 1 = Real.pi / 3)
    (h2 : angleAt M 2 = 5 * Real.pi / 12) :
    ∃ (ψ : ↥(cotFieldOf M) →+* ℝ) (h : Real.sqrt 3 ∈ cotFieldOf M), ψ ⟨Real.sqrt 3, h⟩ = -Real.sqrt 3 := by
  obtain ⟨K, ψ, h3K, hψ⟩ := exists_field_conj3
  have hF := cotFieldOf_triple2 M h0 h1 h2
  have hle : cotFieldOf M ≤ K := by
    rw [hF]; exact Subfield.closure_le.mpr (by rintro _ rfl; exact h3K)
  have hmem : Real.sqrt 3 ∈ cotFieldOf M := by rw [hF]; exact Subfield.subset_closure rfl
  exact ⟨ψ.comp (Subfield.inclusion hle), hmem, hψ⟩

theorem triple2_rel (M : Tri) (h0 : angleAt M 0 = Real.pi / 4) (h1 : angleAt M 1 = Real.pi / 3)
    (h2 : angleAt M 2 = 5 * Real.pi / 12) :
    sideOpp M 0 = (Real.sqrt 3 - 1) * sideOpp M 2 ∧
      sideOpp M 1 = (Real.sqrt 2 * (3 - Real.sqrt 3) / 2) * sideOpp M 2 := by
  have hp2 := sideOpp_pos_aux M 2
  have s3 := sq3
  have s2 := sq2
  have hs3 : 1 < Real.sqrt 3 := by
    have : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hp0 := sideOpp_pos_aux M 0
  have hp1 := sideOpp_pos_aux M 1
  have e0 := sin_angleAt_mul_sideOpp M 2
  have e0' : (2 : Fin 3) + 1 = 0 := rfl
  simp only [e0'] at e0
  rw [h0, h2, Real.sin_pi_div_four, sin_five_pi_twelve] at e0
  have hA : Real.sqrt 2 * ((Real.sqrt 3 + 1) * sideOpp M 0 - 2 * sideOpp M 2) = 0 := by
    linear_combination (-4) * e0
  have hB : (Real.sqrt 3 + 1) * sideOpp M 0 = 2 * sideOpp M 2 := by
    have := (mul_eq_zero.mp hA).resolve_left hs2.ne'
    linarith
  have hC : sideOpp M 0 = (Real.sqrt 3 - 1) * sideOpp M 2 := by
    have : (Real.sqrt 3 + 1) * (sideOpp M 0 - (Real.sqrt 3 - 1) * sideOpp M 2) = 0 := by
      linear_combination hB - sideOpp M 2 * s3
    have h4 := (mul_eq_zero.mp this).resolve_left (by positivity)
    linarith
  refine ⟨hC, ?_⟩
  have e1 := sin_angleAt_mul_sideOpp M 1
  have e1' : (1 : Fin 3) + 1 = 2 := rfl
  simp only [e1'] at e1
  rw [h2, h1, Real.sin_pi_div_three, sin_five_pi_twelve] at e1
  have hK : 0 < Real.sqrt 2 * (Real.sqrt 3 + 1) / 4 := by positivity
  have hD : (Real.sqrt 2 * (Real.sqrt 3 + 1) / 4) *
      (sideOpp M 1 - (Real.sqrt 2 * (3 - Real.sqrt 3) / 2) * sideOpp M 2) = 0 := by
    linear_combination e1 - sideOpp M 2 * (((2 * Real.sqrt 3 + 3 - Real.sqrt 3 * Real.sqrt 3) / 8) * s2 - (1 / 4) * s3)
  have := (mul_eq_zero.mp hD).resolve_left hK.ne'
  linarith


theorem volume_model_angle1 (T : Tri) :
    volume T.carrier = ENNReal.ofReal (sideOpp T 0 * sideOpp T 2 * Real.sin (angleAt T 1) / 2) := by
  rw [volume_tri_eq T, abs_detTri_angle1 T]

theorem area_eq_of_congruent_angle1 {N : ℕ} (C : CongruentRegionDissection N) :
    volume C.region = ENNReal.ofReal (N * (sideOpp C.model 0 * sideOpp C.model 2 * Real.sin (angleAt C.model 1) / 2)) := by
  have heq : volume C.region = (N : ENNReal) * volume C.model.carrier := by
    rw [volume_region_eq C.toRegionDissection]
    simp only [fun i => Erdos634.CongruentArea.volume_congruent (C.tiles_congruent i)]
    simp
  rw [heq, volume_model_angle1 C.model, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

theorem hsep_triple2 (M : Tri) (h0 : angleAt M 0 = Real.pi / 4) (h1 : angleAt M 1 = Real.pi / 3)
    (h2 : angleAt M 2 = 5 * Real.pi / 12) (ψ : ↥(cotFieldOf M) →+* ℝ) (hs3 : Real.sqrt 3 ∈ cotFieldOf M)
    (hψ : ψ ⟨Real.sqrt 3, hs3⟩ = -Real.sqrt 3) :
    ∀ j j' : Fin 3, j ≠ j' → ∀ m m' : ↥(cotFieldOf M), (m : ℝ) = sideOpp M j → (m' : ℝ) = sideOpp M j' →
      0 ≤ ψ m * ψ m' → False := by
  have hF := cotFieldOf_triple2 M h0 h1 h2
  have hpos : ∀ j, 0 < sideOpp M j := fun j => sideOpp_pos_aux M j
  obtain ⟨r0, r1⟩ := triple2_rel M h0 h1 h2
  have s3 := sq3
  have hs3p : 1 < Real.sqrt 3 := by
    have : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith
  have h3lt : Real.sqrt 3 < 2 := by nlinarith
  have hne1 : Real.sqrt 3 - 1 ≠ 0 := by linarith
  have hmemr : (Real.sqrt 3 - 1) ∈ cotFieldOf M := Subfield.sub_mem _ hs3 (Subfield.one_mem _)
  -- ρ is not in the field
  have hρ : Real.sqrt 2 * (3 - Real.sqrt 3) / 2 ∉ cotFieldOf M := by
    intro h
    apply sqrt2_not_mem_closure_sqrt3
    rw [← hF]
    have h3 : (3 - Real.sqrt 3) ∈ cotFieldOf M := Subfield.sub_mem _ (three_mem' _) hs3
    have hne : (3 - Real.sqrt 3) ≠ 0 := by linarith
    have : Real.sqrt 2 = 2 * (Real.sqrt 2 * (3 - Real.sqrt 3) / 2) / (3 - Real.sqrt 3) := by
      field_simp
    rw [this]
    exact Subfield.div_mem _ (Subfield.mul_mem _ (two_mem' _) h) h3
  have L01 : ∀ m m' : ↥(cotFieldOf M), (m : ℝ) = sideOpp M 0 → (m' : ℝ) = sideOpp M 1 → False := by
    intro m m' hm hm'
    apply hρ
    have e0 : (m : ℝ) = (Real.sqrt 3 - 1) * sideOpp M 2 := by rw [hm, r0]
    have e1 : (m' : ℝ) = (Real.sqrt 2 * (3 - Real.sqrt 3) / 2) * sideOpp M 2 := by rw [hm', r1]
    have hp2 := hpos 2
    have : Real.sqrt 2 * (3 - Real.sqrt 3) / 2 = (m' : ℝ) * (Real.sqrt 3 - 1) / m := by
      rw [e0, e1]; field_simp
    rw [this]
    exact Subfield.div_mem _ (Subfield.mul_mem _ m'.2 hmemr) m.2
  have L12 : ∀ m m' : ↥(cotFieldOf M), (m : ℝ) = sideOpp M 1 → (m' : ℝ) = sideOpp M 2 → False := by
    intro m m' hm hm'
    apply hρ
    have e1 : (m : ℝ) = (Real.sqrt 2 * (3 - Real.sqrt 3) / 2) * m' := by rw [hm, hm', r1]
    have hp2 : (m' : ℝ) ≠ 0 := by rw [hm']; exact (hpos 2).ne'
    have : Real.sqrt 2 * (3 - Real.sqrt 3) / 2 = (m : ℝ) / m' := by rw [e1]; field_simp
    rw [this]
    exact Subfield.div_mem _ m.2 m'.2
  have L02 : ∀ m m' : ↥(cotFieldOf M), (m : ℝ) = sideOpp M 0 → (m' : ℝ) = sideOpp M 2 →
      0 ≤ ψ m * ψ m' → False := by
    intro m m' hm hm' hsign
    let r : ↥(cotFieldOf M) := ⟨Real.sqrt 3 - 1, hmemr⟩
    have hmr : m = r * m' := Subtype.ext (by simp [r, hm, hm', r0])
    have hr : ψ r = -Real.sqrt 3 - 1 := by
      have : r = ⟨Real.sqrt 3, hs3⟩ - 1 := Subtype.ext (by simp [r])
      rw [this, map_sub, map_one, hψ]
    have hm'0 : m' ≠ 0 := fun h => by
      have := hpos 2; rw [← hm', h] at this; simp at this
    have hψm' : ψ m' ≠ 0 := fun h => hm'0 (ψ.injective (by rw [h, map_zero]))
    rw [hmr, map_mul, hr] at hsign
    have hsq : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have : 0 < (ψ m') ^ 2 := by positivity
    nlinarith
  intro j j' hjj m m' hm hm' hsign
  fin_cases j <;> fin_cases j' <;> simp at hjj
  · exact L01 m m' hm hm'
  · exact L02 m m' hm hm' hsign
  · exact L01 m' m hm' hm
  · exact L12 m m' hm hm'
  · exact L02 m' m hm' hm (by rwa [mul_comm])
  · exact L12 m' m hm' hm


/-- **Lemma 3.9, second triple.**  No rectangle `[0,1] x [0,H]` is tiled by congruent copies of a triangle with angles
`(pi/4, pi/3, 5pi/12)` at the vertices `0, 1, 2`. -/
theorem lem39_no_rectangle_triple2 {N : ℕ} (C : CongruentRegionDissection N) {H : ℝ} (hH : 0 < H)
    (hreg : C.region = Rect 1 H)
    (h0 : angleAt C.model 0 = Real.pi / 4) (h1 : angleAt C.model 1 = Real.pi / 3)
    (h2 : angleAt C.model 2 = 5 * Real.pi / 12) : False := by
  have hW : (0 : ℝ) < 1 := one_pos
  obtain ⟨ψ, hs3, hψ⟩ := exists_psi3 C.model h0 h1 h2
  have hsep := hsep_triple2 C.model h0 h1 h2 ψ hs3 hψ
  have hWF : (1 : ℝ) ∈ cotFieldOf C.model := Subfield.one_mem _
  obtain ⟨l, j, hl, hlne, hty⟩ := side_lemma_chain C hW hH hreg hWF ψ hsep
  have hHF := H_mem C hW hH hreg hWF
  have hreg' := swapC_region C hreg
  obtain ⟨l', j', hl', hlne', hty'⟩ := side_lemma_chain (swapC C) hH hW hreg' hHF ψ hsep
  have hWe := chain_sum_eq C hreg hl hty
  have hHe : H = (l'.length : ℝ) * sideOpp C.model j' := chain_sum_eq (swapC C) hreg' hl' hty'
  have hN : 0 < N := by
    obtain ⟨e0, _⟩ := List.exists_mem_of_ne_nil l hlne
    exact Fin.pos e0.i
  have harea := area_eq_of_congruent_angle1 C
  rw [hreg, volume_Rect 1 H hW hH, h1, Real.sin_pi_div_three] at harea
  have hp0 := sideOpp_pos_aux C.model 0
  have hp2 := sideOpp_pos_aux C.model 2
  have hnn : 0 ≤ (N : ℝ) * (sideOpp C.model 0 * sideOpp C.model 2 * (Real.sqrt 3 / 2) / 2) := by positivity
  have harea' : 1 * H = (N : ℝ) * (sideOpp C.model 0 * sideOpp C.model 2 * (Real.sqrt 3 / 2) / 2) :=
    (ENNReal.ofReal_eq_ofReal_iff (by positivity) hnn).mp harea
  obtain ⟨r0, r1⟩ := triple2_rel C.model h0 h1 h2
  set s2 := sideOpp C.model 2 with hs2def
  let P : Fin 3 → ℝ := ![Real.sqrt 3 - 1, Real.sqrt 2 * (3 - Real.sqrt 3) / 2, 1]
  have hsP : ∀ j : Fin 3, sideOpp C.model j = P j * s2 := by
    intro j; fin_cases j
    · simpa [P] using r0
    · simpa [P] using r1
    · simp [P, hs2def]
  have hkey : (l.length : ℝ) * (l'.length : ℝ) * P j * P j' =
      N * ((Real.sqrt 3 - 1) * Real.sqrt 3 / 4) := by
    have e1 : (1 : ℝ) = l.length * (P j * s2) := by rw [hWe, hsP j]
    have e2 : H = l'.length * (P j' * s2) := by rw [hHe, hsP j']
    have e3 : (1 : ℝ) * H = N * ((Real.sqrt 3 - 1) * s2 * s2 * (Real.sqrt 3 / 2) / 2) := by
      rw [harea', r0]
    have e4 : (1 : ℝ) * H = (l.length * (P j * s2)) * (l'.length * (P j' * s2)) := by
      rw [← e2, ← e1]
    have hs2pos : 0 < s2 * s2 := mul_pos hp2 hp2
    apply mul_right_cancel₀ hs2pos.ne'
    linear_combination e3 - e4
  exact triple2_key l.length l'.length N (List.length_pos_iff.mpr hlne) (List.length_pos_iff.mpr hlne') hN j j'
    (by simpa [P] using hkey)

end Erdos634.Laczkovich.L1990X

#print axioms Erdos634.Laczkovich.L1990X.lem39_no_rectangle_triple2
