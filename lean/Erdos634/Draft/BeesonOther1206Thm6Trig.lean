import Mathlib
import Erdos634.Draft.BeesonOther1206Thm6
import Erdos634.Draft.BeesonOOSWrap

/-!
# Beeson, Triangle tiling V (arXiv 1206.2228v2), Theorem 6: the trigonometric derivation of the area equations (15)-(17)

NOTE / UNAUDITED.  2026-10-24 (internal working notes, row BO-V-T6).  Credit: Beeson (statement, printed proof, Lemma 18); Beeson-Rosu,
Zhang, Laczkovich, Herdt, Paliy for the surrounding project.  Formalization debt, not progress on the /goal outcomes.

`BeesonOther1206Thm6.theorem6` started from the three area equations (15)-(17).  Here those are DERIVED, as printed, from
the angle data: the tile has a 120-degree angle, small angles `alpha`, `beta` with `alpha + beta = pi/3`; ABC has angles
`(alpha, 2 alpha, 3 beta)` with sides `(X, Y, Z)` opposite them; the three area equations
`N ab sin(120)/2 = XZ sin 2a = ZY sin a = XY sin 3b` are the printed "area equation written three times" and are the
hypotheses (area of a triangle = 1/2 * two sides * sine of the included angle).  Printed steps reproduced: (12) `sin a`,
(13) `sin 2a`, (14) `sin 3b`, then (15), (16), (17).  The law of sines for the tile (12) is itself derived geometrically
from points of a Euclidean space (`tile120_sines`).  Does NOT use TT-V Theorem 1 / Lemma 7 (refuted by N = 99, 126, 240, 264).
-/

open Real

namespace Erdos634.Draft.BeesonOther1206Thm6Trig

open EuclideanGeometry

/-! ### (12) for a geometric tile -/

theorem tile120_sines {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P] (A B C : P) (hAC : A ≠ C) (hBC : B ≠ C) (h : ∠ A C B = 2 * π / 3) :
    0 < ∠ B A C ∧ 0 < ∠ A B C ∧ ∠ B A C + ∠ A B C = π / 3 ∧ 0 < dist A B ∧
      Real.sin (∠ B A C) = dist B C / dist A B * (√3 / 2) ∧
      Real.sin (∠ A B C) = dist A C / dist A B * (√3 / 2) := by
  have hnc : ¬ Collinear ℝ ({A, C, B} : Set P) := by
    rw [collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi]
    rintro (h1 | h1 | h1 | h1)
    · exact hAC h1
    · exact hBC h1
    · rw [h] at h1; linarith [Real.pi_pos]
    · rw [h] at h1; linarith [Real.pi_pos]
  have hnc1 : ¬ Collinear ℝ ({C, A, B} : Set P) := by rwa [Set.insert_comm]
  have hnc2 : ¬ Collinear ℝ ({A, B, C} : Set P) := by
    have : ({A, B, C} : Set P) = {A, C, B} := by rw [Set.pair_comm B C]
    rwa [this]
  have hAB : A ≠ B := by
    intro e; apply hnc; subst e; simp [collinear_pair]
  have p1 : 0 < ∠ C A B := angle_pos_of_not_collinear hnc1
  have p2 : 0 < ∠ A B C := angle_pos_of_not_collinear hnc2
  have hsum := angle_add_angle_add_angle_eq_pi (p₁ := A) (p₂ := C) B hAC.symm
  rw [angle_comm C B A, angle_comm B A C] at hsum
  rw [h] at hsum
  have hc : 0 < dist A B := dist_pos.2 hAB
  have s3 : Real.sin (2 * π / 3) = √3 / 2 := by
    have : 2 * π / 3 = π - π / 3 := by ring
    rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]
  have l1 := law_sin A C B       -- sin ∠ACB * dist C B = sin ∠BAC * dist B A
  have l2 := law_sin B C A       -- sin ∠BCA * dist C A = sin ∠ABC * dist A B
  rw [h, s3] at l1
  rw [angle_comm B C A, h, s3] at l2
  rw [dist_comm C B, dist_comm B A] at l1
  rw [dist_comm C A] at l2
  refine ⟨by rw [angle_comm]; exact p1, p2, by rw [angle_comm B A C]; linarith, hc, ?_, ?_⟩
  · field_simp; linarith
  · field_simp; linarith

/-! ### (13), (14), then (15)-(17) -/

theorem sin_two_alpha (a b c α : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : c ^ 2 = a ^ 2 + a * b + b ^ 2) (hα0 : 0 < α) (hα : α < π / 2)
    (hsin : Real.sin α = a / c * (√3 / 2)) :
    Real.sin (2 * α) = a * (a + 2 * b) * √3 / (2 * c ^ 2) := by
  have h' : c ^ 2 = b ^ 2 + b * a + a ^ 2 := by linarith
  have hcos := Erdos634.Draft.BeesonOther1206A.lemma18 b a c α hb ha hc h' hα0 hα hsin
  rw [Real.sin_two_mul, hsin, hcos]
  field_simp

theorem sin_three_beta (a b c β : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : c ^ 2 = a ^ 2 + a * b + b ^ 2) (hsin : Real.sin β = b / c * (√3 / 2)) :
    Real.sin (3 * β) = 3 * a * b * (a + b) * √3 / (2 * c ^ 3) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [Real.sin_three_mul, hsin]
  have hc0 : c ≠ 0 := hc.ne'
  have e : c ^ 2 - b ^ 2 = a * (a + b) := by linear_combination h
  field_simp
  have : (3 : ℝ) * (b * √3 * c ^ 2 * 2 ^ 2) - 4 * (b ^ 3 * √3 ^ 3 * 2 ^ 0 * 2 ^ 0) = 3 * b * √3 * (4 * (c ^ 2 - b ^ 2)) := by
    have : √3 ^ 3 = 3 * √3 := by rw [pow_succ, h3]
    rw [this]; ring
  nlinarith [this, e, h3]

/-- Printed equations (15), (16), (17) from the three area equations. -/
theorem area_equations (a b c α β N X Y Z : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : c ^ 2 = a ^ 2 + a * b + b ^ 2) (hα0 : 0 < α) (hβ0 : 0 < β) (hαβ : α + β = π / 3)
    (hsa : Real.sin α = a / c * (√3 / 2)) (hsb : Real.sin β = b / c * (√3 / 2))
    (hA : N * (a * b * √3 / 2) = X * Z * Real.sin (2 * α))
    (hB : N * (a * b * √3 / 2) = Z * Y * Real.sin α)
    (hC : N * (a * b * √3 / 2) = X * Y * Real.sin (3 * β)) :
    N * b * c ^ 2 = X * Z * (a + 2 * b) ∧ N * b * c = Z * Y ∧ N * c ^ 3 = 3 * X * Y * (a + b) := by
  have hα : α < π / 2 := by linarith [Real.pi_pos]
  have s2 := sin_two_alpha a b c α ha hb hc h hα0 hα hsa
  have s3 := sin_three_beta a b c β ha hb hc h hsb
  have h3 : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hc0 : c ≠ 0 := hc.ne'
  have s2' : Real.sin (2 * α) * (2 * c ^ 2) = a * (a + 2 * b) * √3 := by rw [s2]; field_simp
  have s3' : Real.sin (3 * β) * (2 * c ^ 3) = 3 * a * b * (a + b) * √3 := by rw [s3]; field_simp
  have sa' : Real.sin α * c = a * √3 / 2 := by rw [hsa]; field_simp
  have pa : 0 < a * √3 := by positivity
  have pab : 0 < a * b * √3 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have e : a * √3 * (N * b * c ^ 2 - X * Z * (a + 2 * b)) = 0 := by
      linear_combination (2 * c ^ 2) * hA + X * Z * s2'
    rcases mul_eq_zero.1 e with h0 | h0
    · exact absurd h0 pa.ne'
    · linarith
  · have e : a * √3 * (N * b * c - Z * Y) = 0 := by
      linear_combination (2 * c) * hB + 2 * Z * Y * sa'
    rcases mul_eq_zero.1 e with h0 | h0
    · exact absurd h0 pa.ne'
    · linarith
  · have e : a * b * √3 * (N * c ^ 3 - 3 * X * Y * (a + b)) = 0 := by
      linear_combination (2 * c ^ 3) * hC + X * Y * s3'
    rcases mul_eq_zero.1 e with h0 | h0
    · exact absurd h0 pab.ne'
    · linarith

/-- Full printed Theorem 6 from the angle data: formulas for `N, X, Y, Z` and `N >= 264`. -/
theorem theorem6_trig (a b c N X Y Z : ℤ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hN : 0 < N) (hX : 0 < X)
    (hY : 0 < Y) (hZ : 0 < Z)
    (h : c ^ 2 = a ^ 2 + a * b + b ^ 2)
    (hcop : ∀ p : ℤ, Prime p → p ∣ a → p ∣ b → p ∣ c → False)
    (α β : ℝ) (hα0 : 0 < α) (hβ0 : 0 < β) (hαβ : α + β = π / 3)
    (hsa : Real.sin α = (a : ℝ) / c * (√3 / 2)) (hsb : Real.sin β = (b : ℝ) / c * (√3 / 2))
    (hA : (N : ℝ) * (a * b * √3 / 2) = X * Z * Real.sin (2 * α))
    (hB : (N : ℝ) * (a * b * √3 / 2) = Z * Y * Real.sin α)
    (hC : (N : ℝ) * (a * b * √3 / 2) = X * Y * Real.sin (3 * β)) :
    ∃ k : ℤ, 0 < k ∧ N = 3 * k ^ 2 * (a + 2 * b) * (a + b) ∧ X = k * c ^ 2 ∧
      Y = k * c * (a + 2 * b) ∧ Z = 3 * k * b * (a + b) ∧ 264 ≤ N := by
  have hR : (c : ℝ) ^ 2 = (a : ℝ) ^ 2 + a * b + (b : ℝ) ^ 2 := by exact_mod_cast h
  obtain ⟨e15, e16, e17⟩ := area_equations a b c α β N X Y Z (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by exact_mod_cast hc) hR hα0 hβ0 hαβ hsa hsb hA hB hC
  have z15 : N * b * c ^ 2 = X * Z * (a + 2 * b) := by exact_mod_cast e15
  have z16 : N * b * c = Z * Y := by exact_mod_cast e16
  have z17 : N * c ^ 3 = 3 * X * Y * (a + b) := by exact_mod_cast e17
  obtain ⟨k, hk, hNf, hXf, hYf, hZf⟩ := Erdos634.Draft.BeesonOther1206Thm6.theorem6 a b c N X Y Z ha hb hc hN hX h
    hcop z15 z16 z17
  exact ⟨k, hk, hNf, hXf, hYf, hZf, hNf ▸ Erdos634.Draft.BeesonOther1206Thm6.bound264 a b c k ha hb hk h⟩

/-! ### Non-vacuity: the 264 tiling, tile (5,3,7), ABC sides (49,77,72) -/

theorem witness_angles :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ α + β = π / 3 ∧
      Real.sin α = (5 : ℝ) / 7 * (√3 / 2) ∧ Real.sin β = (3 : ℝ) / 7 * (√3 / 2) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h30 : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  set s : ℝ := 5 / 7 * (√3 / 2) with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s < 1 := by
    have : s ^ 2 < 1 := by rw [hs]; nlinarith [h3]
    nlinarith
  have hs2 : s ≤ 1 := hs1.le
  have hs3 : -1 ≤ s := by linarith
  set α : ℝ := Real.arcsin s with hα
  have hsinα : Real.sin α = s := Real.sin_arcsin hs3 hs2
  have hα0 : 0 < α := Real.arcsin_pos.mpr hs0
  have hcosα : Real.cos α = 11 / 14 := by
    have hc0 : 0 ≤ Real.cos α := Real.cos_arcsin_nonneg s
    have : Real.cos α ^ 2 = (11 / 14) ^ 2 := by
      have := Real.sin_sq_add_cos_sq α
      rw [hsinα, hs] at this; nlinarith [h3]
    nlinarith [this]
  have hβ : Real.sin (π / 3 - α) = (3 : ℝ) / 7 * (√3 / 2) := by
    rw [Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_three, hcosα, hsinα, hs]
    ring
  have hlt : α < π / 3 := by
    by_contra hge
    have hge := not_lt.1 hge
    have hsmono : Real.sin (π / 3) ≤ Real.sin α := by
      apply Real.sin_le_sin_of_le_of_le_pi_div_two <;> [linarith [Real.pi_pos]; exact Real.arcsin_le_pi_div_two s; exact hge]
    rw [Real.sin_pi_div_three, hsinα, hs] at hsmono
    nlinarith [h30]
  exact ⟨α, π / 3 - α, hα0, by linarith, by ring, hsinα, hβ⟩

theorem witness_theorem6_trig :
    ∃ k : ℤ, 0 < k ∧ (264 : ℤ) = 3 * k ^ 2 * (5 + 2 * 3) * (5 + 3) ∧ (49 : ℤ) = k * 7 ^ 2 ∧
      (77 : ℤ) = k * 7 * (5 + 2 * 3) ∧ (72 : ℤ) = 3 * k * 3 * (5 + 3) ∧ 264 ≤ (264 : ℤ) := by
  obtain ⟨α, β, hα0, hβ0, hαβ, hsa, hsb⟩ := witness_angles
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hα : α < π / 2 := by linarith [Real.pi_pos]
  have s2 := sin_two_alpha 5 3 7 α (by norm_num) (by norm_num) (by norm_num) (by norm_num) hα0 hα hsa
  have s3 := sin_three_beta 5 3 7 β (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsb
  refine Erdos634.Draft.BeesonOther1206Thm6Trig.theorem6_trig 5 3 7 264 49 77 72 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro p hp h5 h3 _
        have h1 : p ∣ 1 := by
          have := dvd_sub (dvd_mul_of_dvd_right h5 2) (dvd_mul_of_dvd_right h3 3)
          simpa using this
        exact hp.not_dvd_one h1) α β hα0 hβ0 hαβ (by push_cast; exact hsa) (by push_cast; exact hsb) ?_ ?_ ?_ |>.imp
    (fun k hk => ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2⟩)
  · push_cast; rw [s2]; field_simp; ring
  · push_cast; rw [hsa]; ring
  · push_cast; rw [s3]; field_simp; ring

end Erdos634.Draft.BeesonOther1206Thm6Trig
