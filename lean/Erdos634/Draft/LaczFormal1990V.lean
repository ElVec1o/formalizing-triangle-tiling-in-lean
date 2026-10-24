import Mathlib
import Erdos634.Draft.LaczFormal1990S
import Erdos634.Draft.LaczFormal1990U
import Erdos634.Draft.LaczFormal1990T
import Erdos634.Draft.LaczFormal1990C
import Erdos634.Draft.LaczFormal1990D

/-!
# Laczkovich, DCG 48 (2012), Lemma 3.9 (B4), part V: the first triple `(pi/8, pi/4, 5pi/8)`

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (DCG 48 (2012), Lemma 3.9, pp.343-345), Beeson-Zhang.
`lem39_no_rectangle_triple1`: no `CongruentRegionDissection` of `[0,1] x [0,H]` has model angles `(pi/8, pi/4, 5pi/8)` at vertices
`0,1,2`.  Inputs: B1 (`L1990F6c.abscissas_in_field`, via `L1990R`), B2 (`L1990L`), the walk (`L1990N`, `L1990S`),
the conjugate tiling (`L1990P`), angle bookkeeping (`L1990U`), arithmetic (`L1990T`, `L1990C`, Combi2).  No hypothesis beyond the statement.
-/

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.Laczkovich.L1990N Erdos634.Laczkovich.L1990M
  Erdos634.RegionDissection Erdos634.Laczkovich.L1990S Erdos634.Laczkovich.L1990L Erdos634.Laczkovich.L1990H
  Erdos634.Draft.LaczFormal.Thm21 MeasureTheory Erdos634.CertCoord Erdos634.Laczkovich.L1990A
  Erdos634.Laczkovich.L1990C Erdos634.Laczkovich.L1990D Erdos634.Laczkovich.L1990R Erdos634.Laczkovich.L1990Q
  Erdos634.Laczkovich.L1990U Erdos634.Laczkovich.L1990T Erdos634.TriLawSin

namespace Erdos634.Laczkovich.L1990V

theorem volume_Rect (W H : ℝ) (hW : 0 < W) (hH : 0 < H) : volume (Rect W H) = ENNReal.ofReal (W * H) := by
  have : Rect W H = pgramSet 0 (mkPt W 0) (mkPt 0 H) := by
    ext z
    constructor
    · rintro ⟨h0, h1, h2, h3⟩
      refine ⟨z 0 / W, ⟨by positivity, by rw [div_le_one hW]; exact h1⟩, z 1 / H,
        ⟨by positivity, by rw [div_le_one hH]; exact h3⟩, ?_⟩
      ext l; fin_cases l <;> simp <;> field_simp
    · rintro ⟨s, ⟨hs0, hs1⟩, t, ⟨ht0, ht1⟩, rfl⟩
      refine ⟨by simp; positivity, by simp; nlinarith, by simp; positivity, by simp; nlinarith⟩
  rw [this, volume_pgramSet]
  congr 1
  simp [cross2, abs_of_pos (mul_pos hW hH)]


theorem modelAngles_eq (M : Tri) : modelAngles M = {angleAt M 0, angleAt M 1, angleAt M 2} := by
  ext a
  simp only [modelAngles, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, rfl⟩
    fin_cases k
    · left; rfl
    · right; left; rfl
    · right; right; rfl
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

theorem cotFieldOf_eq (M : Tri) (a b c : ℝ) (h0 : angleAt M 0 = a) (h1 : angleAt M 1 = b) (h2 : angleAt M 2 = c) :
    cotFieldOf M = cotField a b c := by
  unfold cotFieldOf cotField
  rw [modelAngles_eq, h0, h1, h2]
  simp [Set.image_insert_eq]

theorem cotFieldOf_triple1 (M : Tri) (h0 : angleAt M 0 = Real.pi / 8) (h1 : angleAt M 1 = Real.pi / 4)
    (h2 : angleAt M 2 = 5 * Real.pi / 8) : cotFieldOf M = Subfield.closure {Real.sqrt 2} := by
  rw [cotFieldOf_eq M _ _ _ h0 h1 h2, cotField_pi8]

theorem exists_psi1 (M : Tri) (h0 : angleAt M 0 = Real.pi / 8) (h1 : angleAt M 1 = Real.pi / 4)
    (h2 : angleAt M 2 = 5 * Real.pi / 8) :
    ∃ (ψ : ↥(cotFieldOf M) →+* ℝ) (h : Real.sqrt 2 ∈ cotFieldOf M), ψ ⟨Real.sqrt 2, h⟩ = -Real.sqrt 2 := by
  obtain ⟨K, ψ, h2K, hψ⟩ := exists_field_conj2
  have hF := cotFieldOf_triple1 M h0 h1 h2
  have hle : cotFieldOf M ≤ K := by
    rw [hF]; exact Subfield.closure_le.mpr (by rintro _ rfl; exact h2K)
  have hmem : Real.sqrt 2 ∈ cotFieldOf M := by rw [hF]; exact Subfield.subset_closure rfl
  exact ⟨ψ.comp (Subfield.inclusion hle), hmem, hψ⟩


theorem hsep_triple1 (M : Tri) (h0 : angleAt M 0 = Real.pi / 8) (h1 : angleAt M 1 = Real.pi / 4)
    (h2 : angleAt M 2 = 5 * Real.pi / 8) (ψ : ↥(cotFieldOf M) →+* ℝ) (hs2 : Real.sqrt 2 ∈ cotFieldOf M)
    (hψ : ψ ⟨Real.sqrt 2, hs2⟩ = -Real.sqrt 2) :
    ∀ j j' : Fin 3, j ≠ j' → ∀ m m' : ↥(cotFieldOf M), (m : ℝ) = sideOpp M j → (m' : ℝ) = sideOpp M j' →
      0 ≤ ψ m * ψ m' → False := by
  have hF := cotFieldOf_triple1 M h0 h1 h2
  have hpos : ∀ j, 0 < sideOpp M j := fun j => sideOpp_pos_aux M j
  have hsin4 : Real.sin (Real.pi / 4) ∈ cotFieldOf M := by
    rw [Real.sin_pi_div_four]
    exact Subfield.div_mem _ hs2 (two_mem' _)
  have L01 : ∀ m m' : ↥(cotFieldOf M), (m : ℝ) = sideOpp M 0 → (m' : ℝ) = sideOpp M 1 → False := by
    intro m m' hm hm'
    have e := sin_angleAt_mul_sideOpp M 0
    simp only [zero_add] at e
    rw [h1, h0] at e
    have hne : sideOpp M 1 ≠ 0 := (hpos 1).ne'
    have : Real.sin (Real.pi / 8) = Real.sin (Real.pi / 4) * (m : ℝ) / (m' : ℝ) := by
      rw [hm, hm']; field_simp; linarith
    apply sin_pi8_not_mem
    rw [← hF]
    rw [this]
    exact Subfield.div_mem _ (Subfield.mul_mem _ hsin4 m.2) m'.2
  have L12 : ∀ m m' : ↥(cotFieldOf M), (m : ℝ) = sideOpp M 1 → (m' : ℝ) = sideOpp M 2 → False := by
    intro m m' hm hm'
    have e := sin_angleAt_mul_sideOpp M 1
    have e1 : (1 : Fin 3) + 1 = 2 := rfl
    rw [e1, h2, h1] at e
    have hne : sideOpp M 1 ≠ 0 := (hpos 1).ne'
    have : Real.cos (Real.pi / 8) = Real.sin (Real.pi / 4) * (m' : ℝ) / (m : ℝ) := by
      rw [← sin_five_pi_eight, hm, hm']; field_simp; linarith
    apply cos_pi8_not_mem
    rw [← hF]
    rw [this]
    exact Subfield.div_mem _ (Subfield.mul_mem _ hsin4 m'.2) m.2
  have L02 : ∀ m m' : ↥(cotFieldOf M), (m : ℝ) = sideOpp M 0 → (m' : ℝ) = sideOpp M 2 →
      0 ≤ ψ m * ψ m' → False := by
    intro m m' hm hm' hsign
    have hrel := sideOpp_0_eq_sqrt2m1_mul_sideOpp_2 M h0 h2
    let r : ↥(cotFieldOf M) := ⟨Real.sqrt 2 - 1, Subfield.sub_mem _ hs2 (Subfield.one_mem _)⟩
    have hmr : m = r * m' := Subtype.ext (by simp [r, hm, hm', hrel])
    have hr : ψ r = -Real.sqrt 2 - 1 := by
      have : r = ⟨Real.sqrt 2, hs2⟩ - 1 := Subtype.ext (by simp [r])
      rw [this, map_sub, map_one, hψ]
    have hm'0 : m' ≠ 0 := fun h => by
      have := hpos 2; rw [← hm', h] at this; simp at this
    have hψm' : ψ m' ≠ 0 := fun h => hm'0 (ψ.injective (by rw [h, map_zero]))
    rw [hmr, map_mul, hr] at hsign
    have hsq : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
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


theorem chain_sum_eq {N : ℕ} (C : CongruentRegionDissection N) {W H : ℝ} (hreg : C.region = Rect W H)
    {l : List (BE N)} (hl : Chain C.toRegionDissection W 0 l) {j : Fin 3} (hty : ∀ e ∈ l, tyOf C e = j) :
    W = l.length * sideOpp C.model j := by
  have := hl.sum_width
  rw [sub_zero] at this
  rw [← this]
  have h2 : (l.map (fun e => e.xb C.toRegionDissection - e.xa C.toRegionDissection))
      = l.map (fun _ => sideOpp C.model j) := by
    apply List.map_congr_left; intro e he
    rw [width_ty C hreg (hl.ok e he), hty e he]
  rw [h2, List.map_const', List.sum_replicate, nsmul_eq_mul]

theorem type_ne_one {j : Fin 3} (hj : j ≠ 1) : j = 0 ∨ j = 2 := by
  revert hj; revert j; decide

/-- **Lemma 3.9, first triple.**  No rectangle `[0,1] x [0,H]` is tiled by congruent copies of a triangle with angles
`(pi/8, pi/4, 5pi/8)` at the vertices `0, 1, 2`.  (Rectangles are normalised to a side `1`; the remaining normalisation of
a general rectangle by a similarity is not done here.) -/
theorem lem39_no_rectangle_triple1 {N : ℕ} (C : CongruentRegionDissection N) {H : ℝ} (hH : 0 < H)
    (hreg : C.region = Rect 1 H)
    (h0 : angleAt C.model 0 = Real.pi / 8) (h1 : angleAt C.model 1 = Real.pi / 4)
    (h2 : angleAt C.model 2 = 5 * Real.pi / 8) : False := by
  have hW : (0 : ℝ) < 1 := one_pos
  obtain ⟨ψ, hs2, hψ⟩ := exists_psi1 C.model h0 h1 h2
  have hsep := hsep_triple1 C.model h0 h1 h2 ψ hs2 hψ
  have hWF : (1 : ℝ) ∈ cotFieldOf C.model := Subfield.one_mem _
  have hobt : Real.pi / 2 < angleAt C.model 2 := by rw [h2]; linarith [Real.pi_pos]
  have hac : angleAt C.model 0 < Real.pi / 2 := by rw [h0]; linarith [Real.pi_pos]
  obtain ⟨l, j, hl, hlne, hty⟩ := side_lemma_chain C hW hH hreg hWF ψ hsep
  have hj : j ≠ 1 := by
    rintro rfl
    exact chain_c_false C hW hreg hobt hac 0 l hl hty (Or.inl rfl)
  have hHF := H_mem C hW hH hreg hWF
  have hreg' := swapC_region C hreg
  obtain ⟨l', j', hl', hlne', hty'⟩ := side_lemma_chain (swapC C) hH hW hreg' hHF ψ hsep
  have hj' : j' ≠ 1 := by
    rintro rfl
    exact chain_c_false (swapC C) hH hreg' hobt hac 0 l' hl' hty' (Or.inl rfl)
  have hWe := chain_sum_eq C hreg hl hty
  have hHe := chain_sum_eq (swapC C) hreg' hl' hty'
  have hHe' : H = (l'.length : ℝ) * sideOpp C.model j' := hHe
  have hN : 0 < N := by
    obtain ⟨e0, _⟩ := List.exists_mem_of_ne_nil l hlne
    exact Fin.pos e0.i
  -- area
  have harea := area_eq_of_congruent_pi4 C h1
  rw [hreg, volume_Rect 1 H hW hH] at harea
  have hnn : 0 ≤ (N : ℝ) * (sideOpp C.model 0 * sideOpp C.model 2 * Real.sqrt 2 / 4) := by
    have := sideOpp_pos_aux C.model 0; have := sideOpp_pos_aux C.model 2
    positivity
  have harea' : 1 * H = (N : ℝ) * (sideOpp C.model 0 * sideOpp C.model 2 * Real.sqrt 2 / 4) :=
    (ENNReal.ofReal_eq_ofReal_iff (by positivity) hnn).mp harea
  have hσ : ∀ j : Fin 3, j ≠ 1 → (sideOpp C.model j = sideOpp C.model 0 ∨ sideOpp C.model j = sideOpp C.model 2) := by
    intro j hj
    rcases type_ne_one hj with rfl | rfl
    · left; rfl
    · right; rfl
  exact lem39_b4_conditional_pi8 C.model h0 h2 l.length l'.length N (List.length_pos_iff.mpr hlne)
    (List.length_pos_iff.mpr hlne') hN (sideOpp C.model j) (sideOpp C.model j') (hσ j hj) (hσ j' hj')
    (by rw [← hWe, ← hHe']; exact harea')

end Erdos634.Laczkovich.L1990V

#print axioms Erdos634.Laczkovich.L1990V.lem39_no_rectangle_triple1
