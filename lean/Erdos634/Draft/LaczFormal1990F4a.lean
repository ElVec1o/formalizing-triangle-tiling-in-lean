import Mathlib

/-!
# Laczkovich 1990, Lemma 3 geometry (blocker B1), part F4a: a concave function that is affine on both sides of `x1`

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Lemma 3).  Pure real analysis, no geometry.

`slope_lemma`: if `g` satisfies the (weighted) concavity inequality on `(a, b)` and equals `A + α (x - x1)` on `(a, x1)`
and `B + β (x - x1)` on `(x1, b)`, then `A = B` (no jump) and `β ≤ α` (the slope can only drop).
-/

namespace Erdos634.Laczkovich.L1990F4a

theorem nonneg_of_small {C D R : ℝ} (hR : 0 < R) (h : ∀ r, 0 < r → r < R → r * D ≤ C) : 0 ≤ C := by
  by_contra hC
  have hC' : C < 0 := not_le.1 hC
  have hD : 0 < 2 * (|D| + 1) := by positivity
  set r := min (R / 2) (-C / (2 * (|D| + 1))) with hr
  have hr0 : 0 < r := lt_min (by linarith) (div_pos (by linarith) hD)
  have hrR : r < R := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have h1 := h r hr0 hrR
  have h2 : r ≤ -C / (2 * (|D| + 1)) := min_le_right _ _
  rw [le_div_iff₀ hD] at h2
  have h3 : -(r * |D|) ≤ r * D := by
    have := neg_abs_le D
    nlinarith
  nlinarith [abs_nonneg D]

/-- the weighted concavity inequality of `g` on `(a, b)`. -/
def ConcaveOnIoo (g : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ u w p q : ℝ, a < u → u < b → a < w → w < b → 0 ≤ p → 0 ≤ q → 0 < p + q →
    p * g u + q * g w ≤ (p + q) * g ((p * u + q * w) / (p + q))

/-- **No jump, and the slope can only drop.** -/
theorem slope_lemma {g : ℝ → ℝ} {a x1 b A B α β : ℝ} (hax : a < x1) (hxb : x1 < b)
    (hL : ∀ x, a < x → x < x1 → g x = A + α * (x - x1))
    (hR : ∀ x, x1 < x → x < b → g x = B + β * (x - x1))
    (hc : ConcaveOnIoo g a b) : A = B ∧ β ≤ α := by
  -- first inequality family: `r (β - α) ≤ A - B` for `0 < r < b - x1`
  have I1 : ∀ r, 0 < r → r < b - x1 → r * (β - α) ≤ A - B := by
    intro r hr0 hr1
    set s := (x1 - a) / 2 with hs
    set t := (x1 - a) / 4 with ht
    have hs0 : 0 < s := by rw [hs]; linarith
    have hts : t < s := by rw [ht, hs]; linarith
    have ht0 : 0 < t := by rw [ht]; linarith
    have hu : a < x1 - s := by rw [hs]; linarith
    have hw : x1 + r < b := by linarith
    have h := hc (x1 - s) (x1 + r) (r + t) (s - t) hu (by linarith) (by linarith) hw (by linarith) (by linarith)
      (by linarith)
    have hv : ((r + t) * (x1 - s) + (s - t) * (x1 + r)) / ((r + t) + (s - t)) = x1 - t := by
      have : (r + t) + (s - t) = r + s := by ring
      rw [this]; field_simp; ring
    rw [hv, hL (x1 - s) hu (by linarith), hL (x1 - t) (by linarith) (by linarith),
      hR (x1 + r) (by linarith) hw] at h
    have key : (s - t) * ((B - A) + r * (β - α)) ≤ 0 := by nlinarith [h]
    have : (B - A) + r * (β - α) ≤ 0 := by
      by_contra hcon
      have : 0 < (B - A) + r * (β - α) := not_le.1 hcon
      nlinarith
    linarith
  have I2 : ∀ r, 0 < r → r < x1 - a → r * (β - α) ≤ B - A := by
    intro r hr0 hr1
    set s := (b - x1) / 2 with hs
    set t := (b - x1) / 4 with ht
    have hs0 : 0 < s := by rw [hs]; linarith
    have hts : t < s := by rw [ht, hs]; linarith
    have ht0 : 0 < t := by rw [ht]; linarith
    have hu : a < x1 - r := by linarith
    have hw : x1 + s < b := by rw [hs]; linarith
    have h := hc (x1 - r) (x1 + s) (s - t) (r + t) hu (by linarith) (by linarith) hw (by linarith) (by linarith)
      (by linarith)
    have hv : ((s - t) * (x1 - r) + (r + t) * (x1 + s)) / ((s - t) + (r + t)) = x1 + t := by
      have : (s - t) + (r + t) = r + s := by ring
      rw [this]; field_simp; ring
    rw [hv, hL (x1 - r) hu (by linarith), hR (x1 + t) (by linarith) (by linarith),
      hR (x1 + s) (by linarith) hw] at h
    have key : (s - t) * (r * (β - α) - (B - A)) ≤ 0 := by nlinarith [h]
    have : r * (β - α) - (B - A) ≤ 0 := by
      by_contra hcon
      have : 0 < r * (β - α) - (B - A) := not_le.1 hcon
      nlinarith
    linarith
  have hAB : 0 ≤ A - B := nonneg_of_small (by linarith : 0 < b - x1) I1
  have hBA : 0 ≤ B - A := nonneg_of_small (by linarith : 0 < x1 - a) I2
  have hEq : A = B := by linarith
  refine ⟨hEq, ?_⟩
  have := I1 ((b - x1) / 2) (by linarith) (by linarith)
  have h0 : (b - x1) / 2 * (β - α) ≤ 0 := by rw [hEq] at this; simpa using this
  by_contra hcon
  have : 0 < β - α := by linarith [not_le.1 hcon]
  have : 0 < (b - x1) / 2 * (β - α) := by apply mul_pos <;> linarith
  linarith

end Erdos634.Laczkovich.L1990F4a
