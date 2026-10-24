import Mathlib
import Erdos634.Draft.LaczFormal2B6H

/-!
# DCG 48 (2012), Lemma 3.8 (full statement), part A: helpers

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (DCG 48 (2012), Lemma 3.8), Beeson-Zhang.
`LegRat r rho`: `r` is a rational multiple of `rho` or of `rho⁻¹` (the printed "ratio of the sides of A" is unordered).
`frac_cases`: `m a = s pi/2`, `s <= 4`, `pi/4 < a < pi/2` forces `a` into the five angles of the fractions (8) of the printed proof.
-/

open Erdos634.Geometry Erdos634.TilePlacement

namespace Erdos634.Laczkovich.L2B7A

/-- `r` is a rational multiple of `ρ` or of `ρ⁻¹`. -/
def LegRat (r ρ : ℝ) : Prop := ∃ q : ℚ, r = q * ρ ∨ r = q * ρ⁻¹

theorem LegRat.inv {r ρ : ℝ} (hr : 0 < r) (h : LegRat r ρ) : LegRat r⁻¹ ρ := by
  obtain ⟨q, h | h⟩ := h
  · have hq : (q : ℝ) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at h; linarith
    refine ⟨q⁻¹, Or.inr ?_⟩
    rw [h]; push_cast; rw [mul_inv]
  · have hq : (q : ℝ) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at h; linarith
    refine ⟨q⁻¹, Or.inl ?_⟩
    rw [h]; push_cast; rw [mul_inv, inv_inv]

theorem LegRat.of_rats {r ρ : ℝ} (a b : ℚ) (hb : b ≠ 0) (hr : r = a) (hρ : ρ = b) : LegRat r ρ := by
  refine ⟨a / b, Or.inl ?_⟩
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  push_cast
  rw [hr, hρ]; field_simp

theorem LegRat.of_inv {r ρ : ℝ} (hr : 0 < r) : LegRat r⁻¹ ρ → LegRat r ρ := by
  intro h
  have := LegRat.inv (inv_pos.mpr hr) h
  rwa [inv_inv] at this

theorem angleAt_pos' (T : Tri) (j : Fin 3) : 0 < angleAt T j := Erdos634.MarchFlank.cornerAngle_pos T j

theorem sin_pos' (T : Tri) (j : Fin 3) : 0 < Real.sin (angleAt T j) := Erdos634.Draft.LaczFormal.Thm21.sin_angleAt_pos T j

theorem sideOpp_pos' (T : Tri) (j : Fin 3) : 0 < sideOpp T j := Erdos634.Draft.LaczFormal.Thm21.sideOpp_pos_aux T j

/-- law of sines, any pair -/
theorem side_cross (T : Tri) (i k : Fin 3) :
    sideOpp T i * Real.sin (angleAt T k) = sideOpp T k * Real.sin (angleAt T i) := by
  have h0 := Erdos634.TriLawSin.sin_angleAt_mul_sideOpp T 0
  have h1 := Erdos634.TriLawSin.sin_angleAt_mul_sideOpp T 1
  have h2 := Erdos634.TriLawSin.sin_angleAt_mul_sideOpp T 2
  have e01 : (0 : Fin 3) + 1 = 1 := rfl
  have e12 : (1 : Fin 3) + 1 = 2 := rfl
  have e20 : (2 : Fin 3) + 1 = 0 := rfl
  rw [e01] at h0
  rw [e12] at h1
  rw [e20] at h2
  fin_cases i <;> fin_cases k <;> simp <;> linarith

theorem sideOpp_div_eq_sin (T : Tri) (i k : Fin 3) :
    sideOpp T i / sideOpp T k = Real.sin (angleAt T i) / Real.sin (angleAt T k) := by
  rw [div_eq_div_iff (sideOpp_pos' T k).ne' (sin_pos' T k).ne']
  have := side_cross T i k
  linarith

theorem fin3_perm (L S j : Fin 3) (h1 : L ≠ S) (h2 : L ≠ j) (h3 : S ≠ j) :
    (L = 0 ∧ S = 1 ∧ j = 2) ∨ (L = 0 ∧ S = 2 ∧ j = 1) ∨ (L = 1 ∧ S = 0 ∧ j = 2) ∨
    (L = 1 ∧ S = 2 ∧ j = 0) ∨ (L = 2 ∧ S = 0 ∧ j = 1) ∨ (L = 2 ∧ S = 1 ∧ j = 0) := by
  revert L S j; decide

theorem sum3_perm (f : Fin 3 → ℝ) (L S j : Fin 3) (h1 : L ≠ S) (h2 : L ≠ j) (h3 : S ≠ j) :
    ∑ l, f l = f L + f S + f j := by
  rcases fin3_perm L S j h1 h2 h3 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> (rw [Fin.sum_univ_three] <;> ring)

/-- right angle at `j`: the other two angles add to `π/2`. -/
theorem angle_pair_sum (T : Tri) (L S j : Fin 3) (h1 : L ≠ S) (h2 : L ≠ j) (h3 : S ≠ j)
    (hj : angleAt T j = Real.pi / 2) : angleAt T L + angleAt T S = Real.pi / 2 := by
  have := Erdos634.Laczkovich.L2B6H.angleAt_sum' T
  rcases fin3_perm L S j h1 h2 h3 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> linarith

theorem right_unique (T : Tri) (a b : Fin 3) (ha : angleAt T a = Real.pi / 2) (hb : angleAt T b = Real.pi / 2) : a = b := by
  by_contra hne
  have hs := Erdos634.Laczkovich.L2B6H.angleAt_sum' T
  have p0 := angleAt_pos' T 0
  have p1 := angleAt_pos' T 1
  have p2 := angleAt_pos' T 2
  fin_cases a <;> fin_cases b <;> simp at hne ha hb <;> linarith

theorem frac_cases (m s : ℕ) (hm : 0 < m) (hs : s ≤ 4) (a : ℝ) (h : (m : ℝ) * a = s * Real.pi / 2)
    (hlo : Real.pi / 4 < a) (hhi : a < Real.pi / 2) :
    a = Real.pi / 3 ∨ a = 3 * Real.pi / 8 ∨ a = 3 * Real.pi / 10 ∨ a = 2 * Real.pi / 5 ∨ a = 2 * Real.pi / 7 := by
  have hpi := Real.pi_pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : (m : ℝ) < 2 * s := by
    by_contra hc
    push_neg at hc
    have := mul_nonneg (sub_nonneg.2 hc) hpi.le
    nlinarith [mul_lt_mul_of_pos_left hlo hm']
  have h2 : (s : ℝ) < m := by
    by_contra hc
    push_neg at hc
    have := mul_nonneg (sub_nonneg.2 hc) hpi.le
    nlinarith [mul_lt_mul_of_pos_left hhi hm']
  have h1' : m < 2 * s := by exact_mod_cast h1
  have h2' : s < m := by exact_mod_cast h2
  interval_cases s <;> (try omega) <;> interval_cases m <;> (try omega) <;> push_cast at h <;>
    first
    | (left; linarith)
    | (right; left; linarith)
    | (right; right; left; linarith)
    | (right; right; right; left; linarith)
    | (right; right; right; right; linarith)

end Erdos634.Laczkovich.L2B7A
