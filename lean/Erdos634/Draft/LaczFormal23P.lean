import Mathlib

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 23 (B5), part P: the finite case analysis (26)-(27), p.298-299

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), proof of Theorem 23, pp.297-299), Beeson-Zhang.

`core_*`: let `X <= Y <= Z` be the angles of a triangle in units of `pi` (positive, sum 1, none `1/2`), one of `X, Y` equal to `1/6` or
`1/4`, and suppose `p X + q Y + r Z = v` with `v in {1,2}`, `p = 0` or `q = 0`, `p + q < 2 r` (the reduced non-corner vertex equation (15)
of the printed proof).  Then `(X,Y,Z)` is one of the fourteen candidates (26)-(27) (`L14q`).  Four theorems (the base angle is `X` or `Y`,
the vanishing multiplicity is `q` or `p`); every case is a finite rational computation, closed by `norm_num`.
-/

namespace Erdos634.Laczkovich.L23P

/-- The fourteen candidate triples (26),(27). -/
def L14q (X Y Z : ℚ) : Prop :=
  (X = 1/12 ∧ Y = 1/6 ∧ Z = 3/4) ∨ (X = 1/12 ∧ Y = 1/4 ∧ Z = 2/3) ∨ (X = 1/8 ∧ Y = 1/4 ∧ Z = 5/8) ∨
  (X = 1/6 ∧ Y = 1/6 ∧ Z = 2/3) ∨ (X = 1/6 ∧ Y = 2/9 ∧ Z = 11/18) ∨ (X = 1/6 ∧ Y = 1/4 ∧ Z = 7/12) ∨
  (X = 1/6 ∧ Y = 5/18 ∧ Z = 5/9) ∨ (X = 1/6 ∧ Y = 3/8 ∧ Z = 11/24) ∨ (X = 1/6 ∧ Y = 7/18 ∧ Z = 4/9) ∨
  (X = 1/6 ∧ Y = 5/12 ∧ Z = 5/12) ∨ (X = 1/4 ∧ Y = 5/16 ∧ Z = 7/16) ∨ (X = 1/4 ∧ Y = 1/3 ∧ Z = 5/12) ∨
  (X = 1/4 ∧ Y = 7/20 ∧ Z = 2/5) ∨ (X = 1/4 ∧ Y = 3/8 ∧ Z = 3/8)

theorem r_le_six (X Y Z : ℚ) (p q r v : ℕ) (hXY : X ≤ Y) (hYZ : Y ≤ Z) (hs : X + Y + Z = 1) (hX0 : 0 < X)
    (hv : v = 1 ∨ v = 2) (heq : (p : ℚ) * X + q * Y + r * Z = v) : r ≤ 6 := by
  by_contra h
  push Not at h
  have hr : (7 : ℚ) ≤ r := by exact_mod_cast h
  have hZ : 1 / 3 ≤ Z := by linarith
  have hv2 : (v : ℚ) ≤ 2 := by rcases hv with rfl | rfl <;> norm_num
  have hY0 : 0 < Y := by linarith
  have h1 : (p : ℚ) * X ≥ 0 := by positivity
  have h2 : (q : ℚ) * Y ≥ 0 := by positivity
  nlinarith

set_option hygiene false in
macro "leaf_close" : tactic =>
  `(tactic| first | (norm_num at hX0; done) | (norm_num at hXY; done) | (norm_num at hYZ; done) | (norm_num at hZ; done) | norm_num [L14q])

set_option maxHeartbeats 4000000 in
theorem core_Xq0 (X Y Z : ℚ) (p r v : ℕ) (hX0 : 0 < X) (hXY : X ≤ Y) (hYZ : Y ≤ Z) (hs : X + Y + Z = 1) (hZ : Z ≠ 1 / 2)
    (hlt : p < 2 * r) (hv : v = 1 ∨ v = 2) (hr6 : r ≤ 6) (heq : (p : ℚ) * X + r * Z = v)
    (hB : X = 1 / 6 ∨ X = 1 / 4) : L14q X Y Z := by
  have hr0 : (r : ℚ) ≠ 0 := by
    have : 0 < r := by omega
    exact_mod_cast this.ne'
  have hZ' : Z = ((v : ℚ) - p * X) / r := by field_simp; linarith
  have hY' : Y = 1 - X - Z := by linarith
  subst hY'
  subst hZ'
  rcases hB with rfl | rfl <;> interval_cases r <;> rcases hv with rfl | rfl <;> interval_cases p <;> leaf_close

set_option maxHeartbeats 4000000 in
theorem core_Yp0 (X Y Z : ℚ) (q r v : ℕ) (hX0 : 0 < X) (hXY : X ≤ Y) (hYZ : Y ≤ Z) (hs : X + Y + Z = 1) (hZ : Z ≠ 1 / 2)
    (hlt : q < 2 * r) (hv : v = 1 ∨ v = 2) (hr6 : r ≤ 6) (heq : (q : ℚ) * Y + r * Z = v)
    (hB : Y = 1 / 6 ∨ Y = 1 / 4) : L14q X Y Z := by
  have hr0 : (r : ℚ) ≠ 0 := by
    have : 0 < r := by omega
    exact_mod_cast this.ne'
  have hZ' : Z = ((v : ℚ) - q * Y) / r := by field_simp; linarith
  have hX' : X = 1 - Y - Z := by linarith
  subst hX'
  subst hZ'
  rcases hB with rfl | rfl <;> interval_cases r <;> rcases hv with rfl | rfl <;> interval_cases q <;> leaf_close

set_option maxHeartbeats 4000000 in
theorem core_Xp0 (X Y Z : ℚ) (q r v : ℕ) (hX0 : 0 < X) (hXY : X ≤ Y) (hYZ : Y ≤ Z) (hs : X + Y + Z = 1) (hZ : Z ≠ 1 / 2)
    (hlt : q < 2 * r) (hv : v = 1 ∨ v = 2) (hr6 : r ≤ 6) (heq : (q : ℚ) * Y + r * Z = v)
    (hB : X = 1 / 6 ∨ X = 1 / 4) : L14q X Y Z := by
  by_cases hrq : (r : ℚ) - q = 0
  · exfalso
    have hdeg : (q : ℚ) * (1 - X) = v := by
      have h1 : (r : ℚ) = q := by linarith
      rw [h1] at heq
      have h2 : (q : ℚ) * (Y + Z) = v := by linarith
      have h3 : Y + Z = 1 - X := by linarith
      rw [h3] at h2; exact h2
    have hq : q ≤ 11 := by omega
    rcases hB with rfl | rfl <;> rcases hv with rfl | rfl <;> interval_cases q <;> norm_num at hdeg
  · have hZ' : Z = ((v : ℚ) - q * (1 - X)) / ((r : ℚ) - q) := by
      field_simp
      have h3 : Y = 1 - X - Z := by linarith
      rw [h3] at heq
      linarith
    have hY' : Y = 1 - X - Z := by linarith
    subst hY'
    subst hZ'
    rcases hB with rfl | rfl <;> interval_cases r <;> rcases hv with rfl | rfl <;> interval_cases q <;> leaf_close

set_option maxHeartbeats 4000000 in
theorem core_Yq0 (X Y Z : ℚ) (p r v : ℕ) (hX0 : 0 < X) (hXY : X ≤ Y) (hYZ : Y ≤ Z) (hs : X + Y + Z = 1) (hZ : Z ≠ 1 / 2)
    (hlt : p < 2 * r) (hv : v = 1 ∨ v = 2) (hr6 : r ≤ 6) (heq : (p : ℚ) * X + r * Z = v)
    (hB : Y = 1 / 6 ∨ Y = 1 / 4) : L14q X Y Z := by
  by_cases hrq : (r : ℚ) - p = 0
  · exfalso
    have hdeg : (p : ℚ) * (1 - Y) = v := by
      have h1 : (r : ℚ) = p := by linarith
      rw [h1] at heq
      have h2 : (p : ℚ) * (X + Z) = v := by linarith
      have h3 : X + Z = 1 - Y := by linarith
      rw [h3] at h2; exact h2
    have hp : p ≤ 11 := by omega
    rcases hB with rfl | rfl <;> rcases hv with rfl | rfl <;> interval_cases p <;> norm_num at hdeg
  · have hZ' : Z = ((v : ℚ) - p * (1 - Y)) / ((r : ℚ) - p) := by
      field_simp
      have h3 : X = 1 - Y - Z := by linarith
      rw [h3] at heq
      linarith
    have hX' : X = 1 - Y - Z := by linarith
    subst hX'
    subst hZ'
    rcases hB with rfl | rfl <;> interval_cases r <;> rcases hv with rfl | rfl <;> interval_cases p <;> leaf_close

/-- **Step I, arithmetic core**: the reduced non-corner vertex equation forces one of the fourteen candidates. -/
theorem stepI_core (X Y Z : ℚ) (p q r v : ℕ) (hX0 : 0 < X) (hXY : X ≤ Y) (hYZ : Y ≤ Z) (hs : X + Y + Z = 1)
    (hZ : Z ≠ 1 / 2) (hpq : p = 0 ∨ q = 0) (hlt : p + q < 2 * r) (hv : v = 1 ∨ v = 2)
    (heq : (p : ℚ) * X + q * Y + r * Z = v) (hb : X = 1 / 6 ∨ X = 1 / 4 ∨ Y = 1 / 6 ∨ Y = 1 / 4) :
    L14q X Y Z := by
  have hr6 := r_le_six X Y Z p q r v hXY hYZ hs hX0 hv heq
  rcases hpq with rfl | rfl
  · -- p = 0
    simp only [Nat.cast_zero, zero_mul, zero_add] at heq
    rcases hb with h | h | h | h
    · exact core_Xp0 X Y Z q r v hX0 hXY hYZ hs hZ (by omega) hv hr6 heq (Or.inl h)
    · exact core_Xp0 X Y Z q r v hX0 hXY hYZ hs hZ (by omega) hv hr6 heq (Or.inr h)
    · exact core_Yp0 X Y Z q r v hX0 hXY hYZ hs hZ (by omega) hv hr6 heq (Or.inl h)
    · exact core_Yp0 X Y Z q r v hX0 hXY hYZ hs hZ (by omega) hv hr6 heq (Or.inr h)
  · simp only [Nat.cast_zero, zero_mul, add_zero] at heq
    rcases hb with h | h | h | h
    · exact core_Xq0 X Y Z p r v hX0 hXY hYZ hs hZ (by omega) hv hr6 heq (Or.inl h)
    · exact core_Xq0 X Y Z p r v hX0 hXY hYZ hs hZ (by omega) hv hr6 heq (Or.inr h)
    · exact core_Yq0 X Y Z p r v hX0 hXY hYZ hs hZ (by omega) hv hr6 heq (Or.inl h)
    · exact core_Yq0 X Y Z p r v hX0 hXY hYZ hs hZ (by omega) hv hr6 heq (Or.inr h)

end Erdos634.Laczkovich.L23P
