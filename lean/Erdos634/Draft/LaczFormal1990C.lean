-- Draft/LaczFormal1990C.lean -- Laczkovich, DCG 48 (2012), Lemma 3.9 (B4 algebraic inputs):
--   (i) the Galois automorphism of Q(√2) sending √2 to −√2;
--   (ii) law-of-sines ratio for the first triple: sideOpp(0) = (√2−1)·sideOpp(2);
--   (iii) the conditional B4 conclusion: IF the walk equation gives each rectangle side as a
--         natural-number multiple of sideOpp(0) or sideOpp(2), and N tile-areas fill the
--         rectangle, THEN False (via `lem39_area_sqrt2`).
--
-- STATUS (header refreshed 2026-10-24, comment-only edit): this file proves only the three algebraic inputs (i)-(iii) above.  The
--   geometry that an earlier version of this header listed as "NOT done" (walk equation giving pure multiples, area identity,
--   angle bookkeeping, B1-B3) IS now formalized in later modules: LaczFormal1990R (coordinates in F, uses B1), 1990S (side lemma),
--   1990T/W (arithmetic), 1990U (angle bookkeeping), 1990V/X/Y (lem39_no_rectangle_triple1/2/3), and the labelling-free final
--   statement `Erdos634.Laczkovich.L1990Z3.lem39_no_rectangle` (Draft/LaczFormal1990Z3.lean).  The conditional (iii) here is
--   therefore superseded by that theorem; it is kept as an arithmetic ingredient only.
--
-- NOTE, UNAUDITED.  Credit: Laczkovich (Combinatorica 10 (1990); DCG 48 (2012), Lemma 3.9),
-- Beeson-Zhang.
import Erdos634.Draft.LaczFormal1990A
import Erdos634.Draft.LaczFormalCombi2
import Erdos634.Draft.QuadConj
import Erdos634.TriLawSin
import Erdos634.Draft.LaczFormalThm21Area

open scoped Classical
open Erdos634.Geometry Erdos634.TilePlacement Erdos634.TriLawSin
open Erdos634.Laczkovich.Combi2
open Erdos634.Draft.LaczFormal.Thm21

namespace Erdos634.Laczkovich.L1990C

/-! ## 1. Galois automorphism of Q(√2) -/

/-- **Galois automorphism of Q(√2)**: there is a subfield K ≥ Q ∪ {√2} and a ring homomorphism
`ψ : K →+* ℝ` sending √2 to −√2.  Proved by `exists_conj` (from QuadConj) with E = ℚ, x = √2. -/
theorem exists_field_conj2 :
    ∃ (K : Subfield ℝ) (ψ : K →+* ℝ) (h2K : Real.sqrt 2 ∈ K),
      ψ ⟨Real.sqrt 2, h2K⟩ = -Real.sqrt 2 := by
  have hx2 : Real.sqrt 2 ^ 2 ∈ (algebraMap ℚ ℝ).fieldRange := by
    rw [Real.sq_sqrt (by norm_num)]
    exact ⟨2, by norm_num⟩
  have hx : Real.sqrt 2 ∉ (algebraMap ℚ ℝ).fieldRange := by
    rintro ⟨q, hq⟩
    exact irrational_sqrt_two ⟨q, hq⟩
  obtain ⟨K, ψ, -, hxK, hψx, -⟩ := Erdos634.Draft.QuadConj.exists_conj _ (Real.sqrt 2) hx2 hx
  exact ⟨K, ψ, hxK, hψx⟩

/-! ## 2. Trig helpers for the first triple (π/8, π/4, 5π/8) -/

/-- sin(5π/8) = cos(π/8), used in the law-of-sines ratio. -/
theorem sin_five_pi_eight : Real.sin (5 * Real.pi / 8) = Real.cos (Real.pi / 8) := by
  simp only [show 5 * Real.pi / 8 = Real.pi / 2 + Real.pi / 8 from by ring,
             Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two, one_mul, zero_mul, add_zero]

/-- sin(π/8) / cos(π/8) = √2 − 1 (from cot(π/8) = √2 + 1). -/
theorem tan_pi_eight : Real.sin (Real.pi / 8) / Real.cos (Real.pi / 8) = Real.sqrt 2 - 1 := by
  have hcos : Real.cos (Real.pi / 8) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne'
  have hsin : Real.sin (Real.pi / 8) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hcot : Real.cos (Real.pi / 8) / Real.sin (Real.pi / 8) = Real.sqrt 2 + 1 := by
    have h := Erdos634.Laczkovich.L1990A.lcot_pi_eight
    simp only [Erdos634.Laczkovich.L1990A.lcot] at h
    exact h
  rw [div_eq_iff hcos]
  have hcos_eq : Real.cos (Real.pi / 8) = (Real.sqrt 2 + 1) * Real.sin (Real.pi / 8) := by
    rwa [div_eq_iff hsin] at hcot
  have hprod : (Real.sqrt 2 - 1) * (Real.sqrt 2 + 1) = 1 := by nlinarith
  calc Real.sin (Real.pi / 8)
      = (Real.sqrt 2 - 1) * (Real.sqrt 2 + 1) * Real.sin (Real.pi / 8) := by
          rw [hprod]; ring
    _ = (Real.sqrt 2 - 1) * ((Real.sqrt 2 + 1) * Real.sin (Real.pi / 8)) := by ring
    _ = (Real.sqrt 2 - 1) * Real.cos (Real.pi / 8) := by rw [← hcos_eq]

/-! ## 3. Law-of-sines ratio for the model -/

/-- For a triangle T with `angleAt 0 = π/8` and `angleAt 2 = 5π/8`:
`sideOpp T 0 / sideOpp T 2 = sin(π/8) / sin(5π/8)`. -/
private theorem sideOpp_0_div_2_eq_sin_ratio (T : Tri)
    (h0 : angleAt T 0 = Real.pi / 8) (h2 : angleAt T 2 = 5 * Real.pi / 8) :
    sideOpp T 0 / sideOpp T 2 = Real.sin (Real.pi / 8) / Real.sin (5 * Real.pi / 8) := by
  have hJ0 := sin_angleAt_mul_sideOpp T 0   -- sin(angleAt T 1) · sideOpp T 0 = sin(angleAt T 0) · sideOpp T 1
  have hJ1 := sin_angleAt_mul_sideOpp T 1   -- sin(angleAt T 2) · sideOpp T 1 = sin(angleAt T 1) · sideOpp T 2
  have hJ01 : (0 : Fin 3) + 1 = 1 := rfl
  have hJ12 : (1 : Fin 3) + 1 = 2 := rfl
  rw [hJ01] at hJ0
  rw [hJ12] at hJ1
  have hs1 : 0 < Real.sin (angleAt T 1) := sin_angleAt_pos T 1
  have hc0 : 0 < sideOpp T 0 := sideOpp_pos_aux T 0
  have hc2 : 0 < sideOpp T 2 := sideOpp_pos_aux T 2
  have hs0 : 0 < Real.sin (Real.pi / 8) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hs2 : 0 < Real.sin (5 * Real.pi / 8) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  -- From the two law-of-sines applications, derive sin(α₂)*sideOpp(0) = sin(α₀)*sideOpp(2)
  have key : Real.sin (angleAt T 2) * sideOpp T 0 = Real.sin (angleAt T 0) * sideOpp T 2 :=
    mul_left_cancel₀ hs1.ne' (show Real.sin (angleAt T 1) * (Real.sin (angleAt T 2) * sideOpp T 0) =
        Real.sin (angleAt T 1) * (Real.sin (angleAt T 0) * sideOpp T 2) by
      calc Real.sin (angleAt T 1) * (Real.sin (angleAt T 2) * sideOpp T 0)
          = Real.sin (angleAt T 2) * (Real.sin (angleAt T 1) * sideOpp T 0) := by ring
        _ = Real.sin (angleAt T 2) * (Real.sin (angleAt T 0) * sideOpp T 1) := by rw [hJ0]
        _ = Real.sin (angleAt T 0) * (Real.sin (angleAt T 2) * sideOpp T 1) := by ring
        _ = Real.sin (angleAt T 0) * (Real.sin (angleAt T 1) * sideOpp T 2) := by rw [hJ1]
        _ = Real.sin (angleAt T 1) * (Real.sin (angleAt T 0) * sideOpp T 2) := by ring)
  rw [div_eq_div_iff hc2.ne' hs2.ne', ← h0, ← h2]
  linear_combination key

/-- **B4 law-of-sines input**: for a triangle T with `angleAt 0 = π/8` and `angleAt 2 = 5π/8`,
`sideOpp T 0 = (√2 − 1) · sideOpp T 2`. -/
theorem sideOpp_0_eq_sqrt2m1_mul_sideOpp_2 (T : Tri) (h0 : angleAt T 0 = Real.pi / 8)
    (h2 : angleAt T 2 = 5 * Real.pi / 8) :
    sideOpp T 0 = (Real.sqrt 2 - 1) * sideOpp T 2 := by
  have hc2 : 0 < sideOpp T 2 := sideOpp_pos_aux T 2
  have hratio := sideOpp_0_div_2_eq_sin_ratio T h0 h2
  rw [sin_five_pi_eight] at hratio
  rw [show Real.sin (Real.pi / 8) / Real.cos (Real.pi / 8) = Real.sqrt 2 - 1 from tan_pi_eight] at hratio
  rwa [div_eq_iff hc2.ne'] at hratio

/-! ## 4. Conditional B4 conclusion for the first triple -/

/-- **B4 conditional for the first triple (π/8, π/4, 5π/8).**
Given:
* tile model T with `angleAt 0 = π/8`, `angleAt 2 = 5π/8`;
* the walk equation (geometry, not proved here): each rectangle side W, H equals a
  natural-number multiple p·σ₁ or q·σ₂ of `sideOpp T 0` or `sideOpp T 2`;
* the area equation (geometry, not proved here): W·H = t · (area of one tile)
  where tile_area = sideOpp(0)·sideOpp(2)·√2/4.
Then False (by `lem39_area_sqrt2`).

This is the full algebraic content of B4; the remaining geometry is the walk argument
(B1+B2+B3+boundary-walk, ~500 lines) and the area identity (~100 lines).
Credit: Laczkovich (DCG 48 (2012), Lemma 3.9). -/
theorem lem39_b4_conditional_pi8 (T : Tri)
    (h0 : angleAt T 0 = Real.pi / 8)
    (h2 : angleAt T 2 = 5 * Real.pi / 8)
    (p q t : ℕ) (hp : 0 < p) (hq : 0 < q) (ht : 0 < t)
    (σ₁ σ₂ : ℝ)
    (hσ₁ : σ₁ = sideOpp T 0 ∨ σ₁ = sideOpp T 2)
    (hσ₂ : σ₂ = sideOpp T 0 ∨ σ₂ = sideOpp T 2)
    (harea : ((p : ℝ) * σ₁) * ((q : ℝ) * σ₂) =
      t * (sideOpp T 0 * sideOpp T 2 * Real.sqrt 2 / 4)) :
    False := by
  have hc0 : 0 < sideOpp T 0 := sideOpp_pos_aux T 0
  have hc2 : 0 < sideOpp T 2 := sideOpp_pos_aux T 2
  have hab : sideOpp T 0 = (Real.sqrt 2 - 1) * sideOpp T 2 :=
    sideOpp_0_eq_sqrt2m1_mul_sideOpp_2 T h0 h2
  exact lem39_area_sqrt2 hc2 hc0 hab p q t hp hq ht σ₁ σ₂ hσ₁ hσ₂ harea

end Erdos634.Laczkovich.L1990C

#check @Erdos634.Laczkovich.L1990C.exists_field_conj2
#check @Erdos634.Laczkovich.L1990C.sideOpp_0_eq_sqrt2m1_mul_sideOpp_2
#check @Erdos634.Laczkovich.L1990C.lem39_b4_conditional_pi8
