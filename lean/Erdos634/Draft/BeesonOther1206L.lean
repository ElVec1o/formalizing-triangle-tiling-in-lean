-- Draft/BeesonOther1206L.lean -- Beeson, "Triangle tiling I" (arXiv 1206.2231), Lemma 21 and Theorem 3 (algebraic part).
-- Credit: Beeson (statements, printed proofs); Laczkovich, Zhang, Herdt, Rosu, Paliy for the surrounding project.
-- NOTE / UNAUDITED.  2026-10-24.
-- WHAT THIS FILE DOES.  The data of Lemma 21 are real a, b, L = sqrt(N/2) with a^2+b^2 = 1 and the integer matrix
-- equations  p a + d b + e = L,  g a + m b + f = L,  h a + l b + r = 2 L a  (first, second, third side of ABC), plus
-- "N/2 is not a sum of two rational squares" (equivalently of two integer squares, `lemma4`).
-- The printed Lemma 21 proof does not go through algebraically.  Formalized below:
--  * (S1) printed Lemma 18 (Q(a) = Q(b)) fails when d = 0: N = 14, a = sqrt7/4, b = 3/4 (`counter_d0`);
--  * (S2) the printed norm step "e(p^2+d^2) = 0" (the coefficient of lambda) is a sign slip: the product
--    (S-(L-e)^2)(S-(L+e)^2) is rational; the algebraic system admits e = 1: N = 14, p = 0, d = 4, e = 1 (`counter_e`);
--  * (S3) printed (iii) contradicts printed (22), (23): d a - p b = mu is a nonzero rational edge relation
--    (`edge_relation_exists`, full relation space `rel_space`); the printed "p>0, d>0, so u = v = 0" ignores signs;
--  * (ii) (second row equals first) proved cleanly from (22), (23) (`rows_equal`), with the printed index slips
--    ("d/(d^2+p^2) = g/(g^2+m^2)" should read p/(p^2+d^2) = g/(g^2+m^2); "g != 0" should read m != 0) corrected.
-- Theorem 3 itself is NOT proved (needs the geometric part of Lemma 21 plus the 270-line nice-tiling induction);
-- only its conclusion predicate and controls are here.  Controls: right-tile reptile counts satisfy it; N = 6
-- (30-60-90, alpha = pi/6 rational) violates the conclusion, so the irrationality hypothesis is needed.
import Mathlib
import Erdos634.Draft.BeesonOther1206B

namespace Erdos634.Draft.BeesonOther1206L

/-- Conclusion of TT-I Theorem 3: `N/2` is a square or a sum of two integer squares (a square is the case y = 0). -/
def Thm3Conc (N : ℕ) : Prop := ∃ x y : ℕ, N = 2 * (x ^ 2 + y ^ 2)

theorem ctl_N2 : Thm3Conc 2 := ⟨1, 0, by norm_num⟩
theorem ctl_N4 : Thm3Conc 4 := ⟨1, 1, by norm_num⟩
theorem ctl_N8 : Thm3Conc 8 := ⟨2, 0, by norm_num⟩
theorem ctl_N10 : Thm3Conc 10 := ⟨2, 1, by norm_num⟩   -- 1:2 right triangle, 5 tiles per half
theorem ctl_N50 : Thm3Conc 50 := ⟨5, 0, by norm_num⟩   -- 3-4-5 quadratic tiling of a half, 25 tiles

theorem ctl_N6_fails : ¬ Thm3Conc 6 := by
  rintro ⟨x, y, h⟩
  have hx : x ≤ 2 := by nlinarith
  have hy : y ≤ 2 := by nlinarith
  interval_cases x <;> interval_cases y <;> omega

theorem ctl_N12_fails : ¬ Thm3Conc 12 := by
  rintro ⟨x, y, h⟩
  have hx : x ≤ 3 := by nlinarith
  have hy : y ≤ 3 := by nlinarith
  interval_cases x <;> interval_cases y <;> omega

/-! ### Rational linear independence of `1, L` -/

theorem lin_indep (L : ℝ) (hL : ∀ q : ℚ, (q : ℝ) ≠ L) (r s : ℚ) (h : (r : ℝ) + s * L = 0) :
    r = 0 ∧ s = 0 := by
  by_cases hs : s = 0
  · subst hs
    simp at h
    exact ⟨by exact_mod_cast h, rfl⟩
  · exfalso
    have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs
    have hLe : L = -(r : ℝ) / s := by field_simp; linarith
    exact hL (-r / s) (by push_cast; exact hLe.symm)

/-! ### Lemma 21 (ii): the second row equals the first -/

theorem rows_equal (L : ℝ) (hL : ∀ q : ℚ, (q : ℝ) ≠ L) (p d g m μ ν : ℚ)
    (hS : 0 < p ^ 2 + d ^ 2) (hT : 0 < g ^ 2 + m ^ 2)
    (ha : ((p : ℝ) * L + d * μ) / (p ^ 2 + d ^ 2) = (g * L + m * ν) / (g ^ 2 + m ^ 2))
    (hb : ((d : ℝ) * L - p * μ) / (p ^ 2 + d ^ 2) = (m * L - g * ν) / (g ^ 2 + m ^ 2)) :
    g = p ∧ m = d := by
  have hS' : ((p : ℝ) ^ 2 + d ^ 2) ≠ 0 := by exact_mod_cast hS.ne'
  have hT' : ((g : ℝ) ^ 2 + m ^ 2) ≠ 0 := by exact_mod_cast hT.ne'
  rw [div_eq_div_iff hS' hT'] at ha hb
  have h1 := lin_indep L hL (d * μ * (g ^ 2 + m ^ 2) - m * ν * (p ^ 2 + d ^ 2))
    (p * (g ^ 2 + m ^ 2) - g * (p ^ 2 + d ^ 2)) (by push_cast; linear_combination ha)
  have h2 := lin_indep L hL (-(p * μ * (g ^ 2 + m ^ 2)) + g * ν * (p ^ 2 + d ^ 2))
    (d * (g ^ 2 + m ^ 2) - m * (p ^ 2 + d ^ 2)) (by push_cast; linear_combination hb)
  have e1 : p * (g ^ 2 + m ^ 2) = g * (p ^ 2 + d ^ 2) := by linarith [h1.2]
  have e2 : d * (g ^ 2 + m ^ 2) = m * (p ^ 2 + d ^ 2) := by linarith [h2.2]
  have h3 : (p * (g ^ 2 + m ^ 2)) ^ 2 + (d * (g ^ 2 + m ^ 2)) ^ 2
      = (g * (p ^ 2 + d ^ 2)) ^ 2 + (m * (p ^ 2 + d ^ 2)) ^ 2 := by rw [e1, e2]
  have h4 : (g ^ 2 + m ^ 2) * (p ^ 2 + d ^ 2) * ((g ^ 2 + m ^ 2) - (p ^ 2 + d ^ 2)) = 0 := by
    linear_combination h3
  have h5 : (g ^ 2 + m ^ 2) = (p ^ 2 + d ^ 2) := by
    rcases mul_eq_zero.mp h4 with h | h
    · exact absurd h (mul_pos hT hS).ne'
    · linarith
  rw [h5] at e1 e2
  exact ⟨(mul_right_cancel₀ hS.ne' e1).symm, (mul_right_cancel₀ hS.ne' e2).symm⟩

/-! ### Lemma 21 (iii) is false given (i): the relation space of `a, b, 1` -/

theorem rel_space (L : ℝ) (hL : ∀ q : ℚ, (q : ℝ) ≠ L) (p d μ : ℚ) (hS : 0 < p ^ 2 + d ^ 2) (a b : ℝ)
    (ha : a = ((p : ℝ) * L + d * μ) / (p ^ 2 + d ^ 2)) (hb : b = ((d : ℝ) * L - p * μ) / (p ^ 2 + d ^ 2))
    (u v w : ℚ) :
    (u : ℝ) * a + v * b + w = 0 ↔ (u * p + v * d = 0 ∧ (u * d - v * p) * μ + w * (p ^ 2 + d ^ 2) = 0) := by
  have hS' : ((p : ℝ) ^ 2 + d ^ 2) ≠ 0 := by exact_mod_cast hS.ne'
  have key : (u : ℝ) * a + v * b + w
      = (((u * d - v * p) * μ + w * (p ^ 2 + d ^ 2) : ℚ) + ((u * p + v * d : ℚ) : ℝ) * L) / (p ^ 2 + d ^ 2) := by
    rw [ha, hb]; push_cast; field_simp; ring
  rw [key]
  constructor
  · intro h
    have h' : (((u * d - v * p) * μ + w * (p ^ 2 + d ^ 2) : ℚ) : ℝ) + ((u * p + v * d : ℚ) : ℝ) * L = 0 := by
      rcases div_eq_zero_iff.mp h with h | h
      · exact h
      · exact absurd h hS'
    have := lin_indep L hL _ _ h'
    exact ⟨this.2, this.1⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]; simp

/-- Printed (22), (23) with `mu` rational and `d != 0` give the nontrivial rational relation `d a - p b - mu = 0`:
the printed claim (iii) "there are no edge relations" contradicts the printed (i) data. -/
theorem edge_relation_exists (L : ℝ) (hL : ∀ q : ℚ, (q : ℝ) ≠ L) (p d μ : ℚ) (hS : 0 < p ^ 2 + d ^ 2) (hd : d ≠ 0)
    (a b : ℝ) (ha : a = ((p : ℝ) * L + d * μ) / (p ^ 2 + d ^ 2))
    (hb : b = ((d : ℝ) * L - p * μ) / (p ^ 2 + d ^ 2)) :
    ∃ u v w : ℚ, u ≠ 0 ∧ (u : ℝ) * a + v * b + w = 0 := by
  refine ⟨d, -p, -μ, hd, ?_⟩
  rw [rel_space L hL p d μ hS a b ha hb]
  constructor <;> ring

/-! ### The algebraic system does not force `e = 0`, nor `d != 0`, nor `Q(a) = Q(b)` (N = 14, N/2 = 7) -/

theorem seven_not_sum : ∀ x y : ℚ, x ^ 2 + y ^ 2 ≠ 7 := by
  intro x y h
  obtain ⟨u, v, huv⟩ := Erdos634.Draft.BeesonOther1206B.lemma4 7 ⟨x, y, by norm_num; linarith⟩
  have hu : u ≤ 2 := by nlinarith
  have hv : v ≤ 2 := by nlinarith
  interval_cases u <;> interval_cases v <;> omega

theorem sqrt7_irr (L : ℝ) (hL : L ^ 2 = 7) : ∀ q : ℚ, (q : ℝ) ≠ L := by
  intro q hq
  apply seven_not_sum q 0
  have : (q : ℝ) ^ 2 = 7 := by rw [hq]; exact hL
  have : ((q ^ 2 : ℚ) : ℝ) = ((7 : ℚ) : ℝ) := by push_cast; exact this
  have := Rat.cast_injective this
  linarith

/-- S2: N = 14, `L^2 = N/2 = 7`; matrix rows (p,d,e) = (0,4,1) for AB and AC, (h,l,r) = (0,2,4) for BC:
all equations of Lemma 21 hold with `e = 1`, so `e = 0` is not an algebraic consequence. -/
theorem counter_e (L : ℝ) (hL : L ^ 2 = 7) (hL0 : 0 < L) :
    0 < (1 + L) / 4 ∧ 0 < (L - 1) / 4 ∧ ((1 + L) / 4) ^ 2 + ((L - 1) / 4) ^ 2 = 1 ∧
    (0 : ℝ) * ((1 + L) / 4) + 4 * ((L - 1) / 4) + 1 = L ∧
    (0 : ℝ) * ((1 + L) / 4) + 2 * ((L - 1) / 4) + 4 = 2 * L * ((1 + L) / 4) ∧
    (∀ x y : ℚ, x ^ 2 + y ^ 2 ≠ 7) ∧ (∀ q : ℚ, (q : ℝ) ≠ L) := by
  have hL1 : 1 < L := by nlinarith
  refine ⟨by linarith, by linarith, by nlinarith, by ring, by nlinarith, seven_not_sum, sqrt7_irr L hL⟩

/-- S1: `d = 0`, rows (4,0,0), BC row (0,2,2): `a = L/4` irrational, `b = 3/4` rational, so printed Lemma 18
(`a` in `Q(b)`) fails; there is no rational `q` with `a = q`. -/
theorem counter_d0 (L : ℝ) (hL : L ^ 2 = 7) (hL0 : 0 < L) :
    0 < L / 4 ∧ (L / 4) ^ 2 + (3 / 4 : ℝ) ^ 2 = 1 ∧ (4 : ℝ) * (L / 4) + 0 * (3 / 4) + 0 = L ∧
    (0 : ℝ) * (L / 4) + 2 * (3 / 4) + 2 = 2 * L * (L / 4) ∧ ¬ ∃ q : ℚ, (q : ℝ) = L / 4 := by
  refine ⟨by linarith, by nlinarith, by ring, by nlinarith, ?_⟩
  rintro ⟨q, hq⟩
  exact sqrt7_irr L hL (4 * q) (by push_cast; linarith)

end Erdos634.Draft.BeesonOther1206L

#print axioms Erdos634.Draft.BeesonOther1206L.rows_equal
#print axioms Erdos634.Draft.BeesonOther1206L.rel_space
#print axioms Erdos634.Draft.BeesonOther1206L.edge_relation_exists
#print axioms Erdos634.Draft.BeesonOther1206L.counter_e
#print axioms Erdos634.Draft.BeesonOther1206L.counter_d0
#print axioms Erdos634.Draft.BeesonOther1206L.ctl_N6_fails
