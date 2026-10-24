import Mathlib
import Erdos634.Draft.LaczFormal1990X

/-!
# Laczkovich, DCG 48 (2012), Lemma 3.9 (B4), part Y: the third triple `(pi/12, pi/4, 2pi/3)`

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (DCG 48 (2012), Lemma 3.9, pp.343-345), Beeson-Zhang.
`lem39_no_rectangle_triple3`: no `CongruentRegionDissection` of `[0,1] x [0,H]` with model angles `(pi/12, pi/4, 2pi/3)` at
vertices `0,1,2`.  Proved directly with the same architecture as the other two triples (field `Q(sqrt3)`, conjugation
`sqrt3 -> -sqrt3`, sides `s_1 = (sqrt3+1) s_0`, `s_2 = (sqrt2(3+sqrt3)/2) s_0`), not through the printed reduction to the second triple.
-/

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.Laczkovich.L1990N Erdos634.Laczkovich.L1990M
  Erdos634.RegionDissection Erdos634.Laczkovich.L1990S Erdos634.Laczkovich.L1990L Erdos634.Laczkovich.L1990H
  Erdos634.Draft.LaczFormal.Thm21 MeasureTheory Erdos634.CertCoord Erdos634.Laczkovich.L1990A
  Erdos634.Laczkovich.L1990C Erdos634.Laczkovich.L1990D Erdos634.Laczkovich.L1990R Erdos634.Laczkovich.L1990Q
  Erdos634.Laczkovich.L1990U Erdos634.Laczkovich.L1990T Erdos634.TriLawSin Erdos634.Laczkovich.L1990V
  Erdos634.Laczkovich.L1990W Erdos634.AreaDet Erdos634.CongruentArea Erdos634.Laczkovich.L1990X

namespace Erdos634.Laczkovich.L1990Y

theorem sqrt2_mul_plus_ne_rat (q : ℚ) : Real.sqrt 2 * (Real.sqrt 3 + 1) ≠ q := by
  intro h
  have h1 : (Real.sqrt 2 * (Real.sqrt 3 + 1)) ^ 2 = 8 + 4 * Real.sqrt 3 := by
    have e : (Real.sqrt 2 * (Real.sqrt 3 + 1)) ^ 2 = 2 * (3 + 2 * Real.sqrt 3 + 1) := by
      nlinarith [sq2, sq3]
    rw [e]; ring
  rw [h] at h1
  have : ((-(q ^ 2) + 8 : ℚ) : ℝ) + ((4 : ℚ) : ℝ) * Real.sqrt 3 = 0 := by push_cast; linarith
  have := (lin3 this).2
  norm_num at this

theorem triple3_key (n n' N : ℕ) (hn : 0 < n) (hn' : 0 < n') (hN : 0 < N) (j j' : Fin 3)
    (key : (n : ℝ) * (n' : ℝ) * (![1, Real.sqrt 3 + 1, Real.sqrt 2 * (3 + Real.sqrt 3) / 2] : Fin 3 → ℝ) j *
      (![1, Real.sqrt 3 + 1, Real.sqrt 2 * (3 + Real.sqrt 3) / 2] : Fin 3 → ℝ) j' =
      N * ((3 + Real.sqrt 3) / 4)) : False := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn0' : (0 : ℝ) < n' := by exact_mod_cast hn'
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hnn : (0 : ℝ) < n * n' := mul_pos hn0 hn0'
  have hnnq : (0 : ℚ) < n * n' := by exact_mod_cast hnn
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN0
  have s3 := sq3
  have s2 := sq2
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hq : ∀ (a b : ℚ), (a : ℝ) + b * Real.sqrt 3 = 0 → a = 0 ∧ b = 0 := fun a b h => lin3 h
  have h3pos : 0 < 3 + Real.sqrt 3 := by linarith
  fin_cases j <;> fin_cases j' <;> simp at key
  · obtain ⟨e1, e2⟩ := hq (n * n' - 3 * N / 4) (-(N : ℚ) / 4) (by push_cast; nlinarith [key])
    linarith
  · obtain ⟨e1, e2⟩ := hq (n * n' - 3 * N / 4) (n * n' - N / 4) (by push_cast; nlinarith [key])
    linarith
  · have h1 : Real.sqrt 2 = ((N : ℚ) / (2 * (n * n')) : ℚ) := by
      push_cast; field_simp; nlinarith [mul_pos h3pos hnn, mul_pos h3pos hN0]
    exact sqrt2_ne_rat _ h1
  · obtain ⟨e1, e2⟩ := hq (n * n' - 3 * N / 4) (n * n' - N / 4) (by push_cast; nlinarith [key])
    linarith
  · obtain ⟨e1, e2⟩ := hq (4 * (n * n') - 3 * N / 4) (2 * (n * n') - N / 4) (by push_cast; nlinarith [key])
    linarith
  · have h1 : Real.sqrt 2 * (Real.sqrt 3 + 1) = ((N : ℚ) / (2 * (n * n')) : ℚ) := by
      push_cast; field_simp
      have e : (Real.sqrt 3 + 1) * (3 + Real.sqrt 3) = 6 + 4 * Real.sqrt 3 := by nlinarith [s3]
      nlinarith [mul_pos h3pos hnn, mul_pos h3pos hN0]
    exact sqrt2_mul_plus_ne_rat _ h1
  · have h1 : Real.sqrt 2 = ((N : ℚ) / (2 * (n * n')) : ℚ) := by
      push_cast; field_simp; nlinarith [mul_pos h3pos hnn, mul_pos h3pos hN0]
    exact sqrt2_ne_rat _ h1
  · have h1 : Real.sqrt 2 * (Real.sqrt 3 + 1) = ((N : ℚ) / (2 * (n * n')) : ℚ) := by
      push_cast; field_simp
      nlinarith [mul_pos h3pos hnn, mul_pos h3pos hN0]
    exact sqrt2_mul_plus_ne_rat _ h1
  · have e : (Real.sqrt 2 * (3 + Real.sqrt 3) / 2) * (Real.sqrt 2 * (3 + Real.sqrt 3) / 2) = 6 + 3 * Real.sqrt 3 := by
      linear_combination ((9 + 6 * Real.sqrt 3 + Real.sqrt 3 * Real.sqrt 3) / 4) * s2 + (1 / 2) * s3
    have key' : ((n : ℝ) * n') * (6 + 3 * Real.sqrt 3) = N * ((3 + Real.sqrt 3) / 4) := by
      have := congrArg (fun t => ((n : ℝ) * n') * t) e
      simp only at this
      linear_combination key - this
    obtain ⟨e1, e2⟩ := hq (6 * (n * n') - 3 * N / 4) (3 * (n * n') - N / 4) (by push_cast; linear_combination key')
    linarith


theorem sin_pi_twelve' : Real.sin (Real.pi / 12) = Real.sqrt 2 * (Real.sqrt 3 - 1) / 4 := by
  rw [show Real.pi / 12 = Real.pi / 4 - Real.pi / 6 by ring, Real.sin_sub, Real.sin_pi_div_four,
    Real.cos_pi_div_six, Real.cos_pi_div_four, Real.sin_pi_div_six]
  ring

theorem cotFieldOf_triple3 (M : Tri) (h0 : angleAt M 0 = Real.pi / 12) (h1 : angleAt M 1 = Real.pi / 4)
    (h2 : angleAt M 2 = 2 * Real.pi / 3) : cotFieldOf M = Subfield.closure {Real.sqrt 3} := by
  rw [cotFieldOf_eq M _ _ _ h0 h1 h2, cotField_pi12]

theorem exists_psi3' (M : Tri) (h0 : angleAt M 0 = Real.pi / 12) (h1 : angleAt M 1 = Real.pi / 4)
    (h2 : angleAt M 2 = 2 * Real.pi / 3) :
    ∃ (ψ : ↥(cotFieldOf M) →+* ℝ) (h : Real.sqrt 3 ∈ cotFieldOf M), ψ ⟨Real.sqrt 3, h⟩ = -Real.sqrt 3 := by
  obtain ⟨K, ψ, h3K, hψ⟩ := exists_field_conj3
  have hF := cotFieldOf_triple3 M h0 h1 h2
  have hle : cotFieldOf M ≤ K := by
    rw [hF]; exact Subfield.closure_le.mpr (by rintro _ rfl; exact h3K)
  have hmem : Real.sqrt 3 ∈ cotFieldOf M := by rw [hF]; exact Subfield.subset_closure rfl
  exact ⟨ψ.comp (Subfield.inclusion hle), hmem, hψ⟩

theorem triple3_rel (M : Tri) (h0 : angleAt M 0 = Real.pi / 12) (h1 : angleAt M 1 = Real.pi / 4)
    (h2 : angleAt M 2 = 2 * Real.pi / 3) :
    sideOpp M 1 = (Real.sqrt 3 + 1) * sideOpp M 0 ∧
      sideOpp M 2 = (Real.sqrt 2 * (3 + Real.sqrt 3) / 2) * sideOpp M 0 := by
  have hp0 := sideOpp_pos_aux M 0
  have hp1 := sideOpp_pos_aux M 1
  have s3 := sq3
  have s2 := sq2
  have hs3 : 1 < Real.sqrt 3 := by
    have : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have e0 := sin_angleAt_mul_sideOpp M 0
  simp only [zero_add] at e0
  rw [h1, h0, Real.sin_pi_div_four, sin_pi_twelve'] at e0
  have hA : Real.sqrt 2 * ((Real.sqrt 3 - 1) * sideOpp M 1 - 2 * sideOpp M 0) = 0 := by
    linear_combination (-4) * e0
  have hB : (Real.sqrt 3 - 1) * sideOpp M 1 = 2 * sideOpp M 0 := by
    have := (mul_eq_zero.mp hA).resolve_left hs2.ne'
    linarith
  have hC : sideOpp M 1 = (Real.sqrt 3 + 1) * sideOpp M 0 := by
    have : (Real.sqrt 3 - 1) * (sideOpp M 1 - (Real.sqrt 3 + 1) * sideOpp M 0) = 0 := by
      linear_combination hB - sideOpp M 0 * s3
    have h4 := (mul_eq_zero.mp this).resolve_left (by linarith)
    linarith
  refine ⟨hC, ?_⟩
  have e1 := sin_angleAt_mul_sideOpp M 1
  have e1' : (1 : Fin 3) + 1 = 2 := rfl
  simp only [e1'] at e1
  rw [h2, h1, Real.sin_pi_div_four, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
    Real.sin_pi_div_three] at e1
  -- e1 : (√3/2) * s1 = (√2/2) * s2
  have hD : Real.sqrt 2 * (sideOpp M 2 - (Real.sqrt 2 * (3 + Real.sqrt 3) / 2) * sideOpp M 0) = 0 := by
    have hE : Real.sqrt 2 * sideOpp M 2 = Real.sqrt 3 * sideOpp M 1 := by linarith
    rw [hC] at hE
    linear_combination hE - (((3 + Real.sqrt 3) / 2) * sideOpp M 0) * s2 + sideOpp M 0 * s3
  have := (mul_eq_zero.mp hD).resolve_left hs2.ne'
  linarith


theorem hsep_triple3 (M : Tri) (h0 : angleAt M 0 = Real.pi / 12) (h1 : angleAt M 1 = Real.pi / 4)
    (h2 : angleAt M 2 = 2 * Real.pi / 3) (ψ : ↥(cotFieldOf M) →+* ℝ) (hs3 : Real.sqrt 3 ∈ cotFieldOf M)
    (hψ : ψ ⟨Real.sqrt 3, hs3⟩ = -Real.sqrt 3) :
    ∀ j j' : Fin 3, j ≠ j' → ∀ m m' : ↥(cotFieldOf M), (m : ℝ) = sideOpp M j → (m' : ℝ) = sideOpp M j' →
      0 ≤ ψ m * ψ m' → False := by
  have hF := cotFieldOf_triple3 M h0 h1 h2
  have hpos : ∀ j, 0 < sideOpp M j := fun j => sideOpp_pos_aux M j
  obtain ⟨r1, r2⟩ := triple3_rel M h0 h1 h2
  have s3 := sq3
  have hs3p : 1 < Real.sqrt 3 := by
    have : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith
  have hmemr : (Real.sqrt 3 + 1) ∈ cotFieldOf M := Subfield.add_mem _ hs3 (Subfield.one_mem _)
  have hκ : Real.sqrt 2 * (3 + Real.sqrt 3) / 2 ∉ cotFieldOf M := by
    intro h
    apply sqrt2_not_mem_closure_sqrt3
    rw [← hF]
    have h3 : (3 + Real.sqrt 3) ∈ cotFieldOf M := Subfield.add_mem _ (three_mem' _) hs3
    have hne : (3 + Real.sqrt 3) ≠ 0 := by linarith
    have : Real.sqrt 2 = 2 * (Real.sqrt 2 * (3 + Real.sqrt 3) / 2) / (3 + Real.sqrt 3) := by
      field_simp
    rw [this]
    exact Subfield.div_mem _ (Subfield.mul_mem _ (two_mem' _) h) h3
  have L01 : ∀ m m' : ↥(cotFieldOf M), (m : ℝ) = sideOpp M 0 → (m' : ℝ) = sideOpp M 1 →
      0 ≤ ψ m * ψ m' → False := by
    intro m m' hm hm' hsign
    let r : ↥(cotFieldOf M) := ⟨Real.sqrt 3 + 1, hmemr⟩
    have hmr : m' = r * m := Subtype.ext (by simp [r, hm, hm', r1])
    have hr : ψ r = -Real.sqrt 3 + 1 := by
      have : r = ⟨Real.sqrt 3, hs3⟩ + 1 := Subtype.ext (by simp [r])
      rw [this, map_add, map_one, hψ]
    have hm0 : m ≠ 0 := fun h => by
      have := hpos 0; rw [← hm, h] at this; simp at this
    have hψm : ψ m ≠ 0 := fun h => hm0 (ψ.injective (by rw [h, map_zero]))
    rw [hmr, map_mul, hr] at hsign
    have : 0 < (ψ m) ^ 2 := by positivity
    nlinarith
  have L02 : ∀ m m' : ↥(cotFieldOf M), (m : ℝ) = sideOpp M 0 → (m' : ℝ) = sideOpp M 2 → False := by
    intro m m' hm hm'
    apply hκ
    have e : (m' : ℝ) = (Real.sqrt 2 * (3 + Real.sqrt 3) / 2) * m := by rw [hm', hm, r2]
    have hp : (m : ℝ) ≠ 0 := by rw [hm]; exact (hpos 0).ne'
    have : Real.sqrt 2 * (3 + Real.sqrt 3) / 2 = (m' : ℝ) / m := by rw [e]; field_simp
    rw [this]
    exact Subfield.div_mem _ m'.2 m.2
  have L12 : ∀ m m' : ↥(cotFieldOf M), (m : ℝ) = sideOpp M 1 → (m' : ℝ) = sideOpp M 2 → False := by
    intro m m' hm hm'
    apply hκ
    have e1 : (m : ℝ) = (Real.sqrt 3 + 1) * sideOpp M 0 := by rw [hm, r1]
    have e2 : (m' : ℝ) = (Real.sqrt 2 * (3 + Real.sqrt 3) / 2) * sideOpp M 0 := by rw [hm', r2]
    have hp0 := hpos 0
    have hne : Real.sqrt 3 + 1 ≠ 0 := by linarith
    have : Real.sqrt 2 * (3 + Real.sqrt 3) / 2 = (m' : ℝ) * (Real.sqrt 3 + 1) / m := by
      rw [e1, e2]; field_simp
    rw [this]
    exact Subfield.div_mem _ (Subfield.mul_mem _ m'.2 hmemr) m.2
  intro j j' hjj m m' hm hm' hsign
  fin_cases j <;> fin_cases j' <;> simp at hjj
  · exact L01 m m' hm hm' hsign
  · exact L02 m m' hm hm'
  · exact L01 m' m hm' hm (by rwa [mul_comm])
  · exact L12 m m' hm hm'
  · exact L02 m' m hm' hm
  · exact L12 m' m hm' hm

/-- **Lemma 3.9, third triple.**  No rectangle `[0,1] x [0,H]` is tiled by congruent copies of a triangle with angles
`(pi/12, pi/4, 2pi/3)` at the vertices `0, 1, 2`. -/
theorem lem39_no_rectangle_triple3 {N : ℕ} (C : CongruentRegionDissection N) {H : ℝ} (hH : 0 < H)
    (hreg : C.region = Rect 1 H)
    (h0 : angleAt C.model 0 = Real.pi / 12) (h1 : angleAt C.model 1 = Real.pi / 4)
    (h2 : angleAt C.model 2 = 2 * Real.pi / 3) : False := by
  have hW : (0 : ℝ) < 1 := one_pos
  obtain ⟨ψ, hs3, hψ⟩ := exists_psi3' C.model h0 h1 h2
  have hsep := hsep_triple3 C.model h0 h1 h2 ψ hs3 hψ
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
  rw [hreg, volume_Rect 1 H hW hH, h1, Real.sin_pi_div_four] at harea
  have hp0 := sideOpp_pos_aux C.model 0
  have hp2 := sideOpp_pos_aux C.model 2
  have hnn : 0 ≤ (N : ℝ) * (sideOpp C.model 0 * sideOpp C.model 2 * (Real.sqrt 2 / 2) / 2) := by positivity
  have harea' : 1 * H = (N : ℝ) * (sideOpp C.model 0 * sideOpp C.model 2 * (Real.sqrt 2 / 2) / 2) :=
    (ENNReal.ofReal_eq_ofReal_iff (by positivity) hnn).mp harea
  obtain ⟨r1, r2⟩ := triple3_rel C.model h0 h1 h2
  set s0 := sideOpp C.model 0 with hs0def
  let P : Fin 3 → ℝ := ![1, Real.sqrt 3 + 1, Real.sqrt 2 * (3 + Real.sqrt 3) / 2]
  have hsP : ∀ j : Fin 3, sideOpp C.model j = P j * s0 := by
    intro j; fin_cases j
    · simp [P, hs0def]
    · simpa [P] using r1
    · simpa [P] using r2
  have hkey : (l.length : ℝ) * (l'.length : ℝ) * P j * P j' = N * ((3 + Real.sqrt 3) / 4) := by
    have e1 : (1 : ℝ) = l.length * (P j * s0) := by rw [hWe, hsP j]
    have e2 : H = l'.length * (P j' * s0) := by rw [hHe, hsP j']
    have s2' := sq2
    have e3 : (1 : ℝ) * H = N * (s0 * s0 * ((3 + Real.sqrt 3) / 4)) := by
      rw [harea', r2]
      linear_combination (N * s0 * s0 * (3 + Real.sqrt 3) / 8) * s2'
    have e4 : (1 : ℝ) * H = (l.length * (P j * s0)) * (l'.length * (P j' * s0)) := by
      rw [← e2, ← e1]
    have hs0pos : 0 < s0 * s0 := mul_pos hp0 hp0
    apply mul_right_cancel₀ hs0pos.ne'
    linear_combination e3 - e4
  exact triple3_key l.length l'.length N (List.length_pos_iff.mpr hlne) (List.length_pos_iff.mpr hlne') hN j j'
    (by simpa [P] using hkey)

end Erdos634.Laczkovich.L1990Y

#print axioms Erdos634.Laczkovich.L1990Y.lem39_no_rectangle_triple3
