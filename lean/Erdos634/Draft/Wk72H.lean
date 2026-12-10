import Erdos634.Draft.Wk72G

/-!
# Wk72H: an upper bound for the area of the regular `n`-gon, `vol (regPoly n ρ) ≤ n · ρ² · T`, `T = (1 - cos α)/sin α = tan (π/n)`, `α = 2π/n`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) 411-425 (Thm 2); the area step of the cover argument (the lower bound is the sum of the pieces).
`regPoly n ρ ⊆ ⋃_k cone n ρ k`, where `cone n ρ k` is the triangle with apex `0` and base the side `k`, as a framed degenerate trapezoid (`c = T`, `B = 2ρT`, `H = ρ`), of area `ρ² T`.
Cover: for `z ∈ regPoly n ρ` take `k` maximising `⟪w_k, z⟫`; the neighbours `k ± 1` give `|q| ≤ p T`, `p ≥ 0` in the frame `(w_k, J w_k)`.
Only this inclusion is needed: with disjoint interiors of the pieces, `Σ vol(P_i) ≤ vol R ≤ n ρ² T`, and the pieces' area test gives `Σ vol(P_i) = n ρ² T`.
-/

namespace Erdos634.Draft.Wk72

open Erdos634.Geometry Erdos634.Draft.Wk38 Erdos634.Draft.Wk56 MeasureTheory
open scoped RealInnerProductSpace ENNReal

theorem wvec_mod (n j : ℕ) (hn : 0 < n) : wvec n j = wvec n (j % n) := by
  have hj : (j : ℝ) = ((j % n : ℕ) : ℝ) + ((j / n : ℕ) : ℝ) * n := by
    have := Nat.mod_add_div j n
    have h2 : ((j % n + n * (j / n) : ℕ) : ℝ) = (j : ℝ) := by exact_mod_cast this
    push_cast at h2
    linarith
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have e : 2 * Real.pi * (j : ℝ) / n = 2 * Real.pi * ((j % n : ℕ) : ℝ) / n + ((j / n : ℕ) : ℝ) * (2 * Real.pi) := by
    rw [hj]; field_simp; try ring
  unfold wvec
  rw [e, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

noncomputable def TT (α : ℝ) : ℝ := (1 - Real.cos α) / Real.sin α

/-- the triangle `{p w_k + q J w_k | 0 ≤ p ≤ ρ, |q| ≤ p T}` as a framed trapezoid -/
noncomputable def cone (n : ℕ) (ρ : ℝ) (k : ℕ) : Set Plane :=
  frImg (pt (ρ * Real.cos (2 * Real.pi * k / n) + ρ * TT (2 * Real.pi / n) * Real.sin (2 * Real.pi * k / n))
            (ρ * Real.sin (2 * Real.pi * k / n) - ρ * TT (2 * Real.pi / n) * Real.cos (2 * Real.pi * k / n)))
    (pt (-Real.sin (2 * Real.pi * k / n)) (Real.cos (2 * Real.pi * k / n)))
    (pt (-Real.cos (2 * Real.pi * k / n)) (-Real.sin (2 * Real.pi * k / n)))
    (trapCoords (TT (2 * Real.pi / n)) (2 * ρ * TT (2 * Real.pi / n)) ρ)

theorem alpha_facts {n : ℕ} (hn : 3 ≤ n) : 0 < Real.sin (2 * Real.pi / n) ∧ Real.cos (2 * Real.pi / n) < 1 := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n := by linarith
  have h0 : 0 < 2 * Real.pi / n := by positivity
  have h1 : 2 * Real.pi / n < Real.pi := by
    rw [div_lt_iff₀ hnp]; nlinarith [Real.pi_pos]
  refine ⟨Real.sin_pos_of_pos_of_lt_pi h0 h1, ?_⟩
  have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) h1.le h0
  simpa using this

theorem TT_nonneg {n : ℕ} (hn : 3 ≤ n) : 0 ≤ TT (2 * Real.pi / n) := by
  obtain ⟨h1, h2⟩ := alpha_facts hn
  unfold TT
  apply div_nonneg <;> linarith

theorem volume_cone {n : ℕ} (hn : 3 ≤ n) {ρ : ℝ} (hρ : 0 < ρ) (k : ℕ) :
    volume (cone n ρ k) = ENNReal.ofReal (ρ ^ 2 * TT (2 * Real.pi / n)) := by
  have hT := TT_nonneg hn
  set β := 2 * Real.pi * (k : ℝ) / n with hβ
  have hu : ‖pt (-Real.sin β) (Real.cos β)‖ = 1 := norm_pt_eq_one (by nlinarith [Real.sin_sq_add_cos_sq β])
  have hv : ‖pt (-Real.cos β) (-Real.sin β)‖ = 1 := norm_pt_eq_one (by nlinarith [Real.sin_sq_add_cos_sq β])
  have huv : ⟪pt (-Real.sin β) (Real.cos β), pt (-Real.cos β) (-Real.sin β)⟫ = 0 := by
    rw [inner_eq]; simp only [pt_zero, pt_one]; ring
  unfold cone
  rw [volume_frImg_trap hu hv huv hT hρ.le (by nlinarith)]
  congr 1
  ring

theorem cone_cover {n : ℕ} (hn : 3 ≤ n) {ρ : ℝ} (z : Plane) (hz : z ∈ regPoly n ρ) : ∃ k : Fin n, z ∈ cone n ρ k := by
  have hn0 : 0 < n := by omega
  obtain ⟨hs, hc⟩ := alpha_facts hn
  set α := 2 * Real.pi / n with hα
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn0⟩, Finset.mem_univ _⟩
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun j : Fin n => ⟪wvec n j, z⟫) hne
  have hmaxN : ∀ j : ℕ, ⟪wvec n j, z⟫ ≤ ⟪wvec n k, z⟫ := by
    intro j
    rw [wvec_mod n j hn0]
    exact hk ⟨j % n, Nat.mod_lt _ hn0⟩ (Finset.mem_univ _)
  have hzk : ⟪wvec n k, z⟫ ≤ ρ := hz k
  refine ⟨k, ?_⟩
  set β := 2 * Real.pi * ((k : ℕ) : ℝ) / n with hβ
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
  set p := Real.cos β * z 0 + Real.sin β * z 1 with hp
  set q := -Real.sin β * z 0 + Real.cos β * z 1 with hq
  have hpk : ⟪wvec n k, z⟫ = p := by rw [inner_eq, wvec_zero, wvec_one]
  have n1 : ⟪wvec n (k + 1), z⟫ = Real.cos α * p + Real.sin α * q := by
    rw [inner_eq, wvec_zero, wvec_one]
    have e : 2 * Real.pi * ((k + 1 : ℕ) : ℝ) / n = β + α := by
      rw [hβ, hα]; push_cast; field_simp; try ring
    rw [e, Real.cos_add, Real.sin_add, hp, hq]; ring
  have n2 : ⟪wvec n (k + (n - 1)), z⟫ = Real.cos α * p - Real.sin α * q := by
    rw [inner_eq, wvec_zero, wvec_one]
    have e : 2 * Real.pi * ((k + (n - 1) : ℕ) : ℝ) / n = (β - α) + 2 * Real.pi := by
      rw [hβ, hα, Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; field_simp; try ring
    rw [e, Real.cos_add_two_pi, Real.sin_add_two_pi, Real.cos_sub, Real.sin_sub, hp, hq]; ring
  have m1 := hmaxN (k + 1)
  have m2 := hmaxN (k + (n - 1))
  rw [n1, hpk] at m1
  rw [n2, hpk] at m2
  rw [hpk] at hzk
  have hp0 : 0 ≤ p := by nlinarith
  have hTs : TT α * Real.sin α = 1 - Real.cos α := by unfold TT; field_simp
  have hq1 : q ≤ p * TT α := by
    have : q * Real.sin α ≤ (p * TT α) * Real.sin α := by nlinarith
    exact le_of_mul_le_mul_right this hs
  have hq2 : -(p * TT α) ≤ q := by
    have : (-(p * TT α)) * Real.sin α ≤ q * Real.sin α := by nlinarith
    exact le_of_mul_le_mul_right this hs
  have hu : ‖pt (-Real.sin β) (Real.cos β)‖ = 1 := norm_pt_eq_one (by nlinarith [Real.sin_sq_add_cos_sq β])
  have hv : ‖pt (-Real.cos β) (-Real.sin β)‖ = 1 := norm_pt_eq_one (by nlinarith [Real.sin_sq_add_cos_sq β])
  have huv : ⟪pt (-Real.sin β) (Real.cos β), pt (-Real.cos β) (-Real.sin β)⟫ = 0 := by
    rw [inner_eq]; simp only [pt_zero, pt_one]; ring
  unfold cone
  rw [mem_frImg_iff hu hv huv]
  have i1 : ⟪z - pt (ρ * Real.cos β + ρ * TT α * Real.sin β) (ρ * Real.sin β - ρ * TT α * Real.cos β), pt (-Real.sin β) (Real.cos β)⟫
      = q + ρ * TT α := by
    rw [inner_eq]; simp only [PiLp.sub_apply, pt_zero, pt_one, hq]
    linear_combination (ρ * TT α) * Real.sin_sq_add_cos_sq β
  have i2 : ⟪z - pt (ρ * Real.cos β + ρ * TT α * Real.sin β) (ρ * Real.sin β - ρ * TT α * Real.cos β), pt (-Real.cos β) (-Real.sin β)⟫
      = ρ - p := by
    rw [inner_eq]; simp only [PiLp.sub_apply, pt_zero, pt_one, hp]
    linear_combination ρ * Real.sin_sq_add_cos_sq β
  rw [i1, i2]
  refine ⟨by linarith, by linarith, ?_, ?_⟩ <;> linarith

theorem volume_regPoly_le {n : ℕ} (hn : 3 ≤ n) {ρ : ℝ} (hρ : 0 < ρ) :
    volume (regPoly n ρ) ≤ ∑ _k : Fin n, ENNReal.ofReal (ρ ^ 2 * TT (2 * Real.pi / n)) := by
  have hsub : regPoly n ρ ⊆ ⋃ k : Fin n, cone n ρ k := by
    intro z hz
    obtain ⟨k, hk⟩ := cone_cover hn z hz
    exact Set.mem_iUnion.mpr ⟨k, hk⟩
  calc volume (regPoly n ρ) ≤ volume (⋃ k : Fin n, cone n ρ k) := measure_mono hsub
    _ ≤ ∑ k : Fin n, volume (cone n ρ k) := measure_iUnion_fintype_le _ _
    _ = _ := by simp only [volume_cone hn hρ]

end Erdos634.Draft.Wk72
