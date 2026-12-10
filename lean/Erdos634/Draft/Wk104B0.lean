import Mathlib

/-!
# Wk104B0: the sign table of a symmetric trapezoid with corners `(0,0), (y+2A, 0), (y+A, H), (A, H)`, 2026-12-01

NOTE, UNAUDITED beyond the build.
-/

namespace Erdos634.Draft.Wk104

/-- x-coordinates of the corners -/
def Xc (y A : ℝ) : Fin 4 → ℝ := ![0, y + 2 * A, y + A, A]
/-- y-coordinates of the corners -/
def Yc (H : ℝ) : Fin 4 → ℝ := ![0, 0, H, H]

/-- orientation of corner `j` with respect to the edge `k → k+1` -/
def tcr (y A H : ℝ) (k j : Fin 4) : ℝ :=
  (Xc y A (k + 1) - Xc y A k) * (Yc H j - Yc H k) - (Yc H (k + 1) - Yc H k) * (Xc y A j - Xc y A k)

theorem tcr_pos {y A H : ℝ} (hy : 0 < y) (hA : 0 < A) (hH : 0 < H) (k j : Fin 4) (h1 : j ≠ k) (h2 : j ≠ k + 1) :
    0 < tcr y A H k j := by
  have p1 : 0 < y * H := mul_pos hy hH
  have p2 : 0 < A * H := mul_pos hA hH
  fin_cases k <;> fin_cases j
  all_goals first
    | exact absurd rfl h1
    | exact absurd rfl h2
    | (simp [tcr, Xc, Yc]; nlinarith)

theorem tcr_nonneg {y A H : ℝ} (hy : 0 < y) (hA : 0 < A) (hH : 0 < H) (k j : Fin 4) : 0 ≤ tcr y A H k j := by
  by_cases h1 : j = k
  · subst h1; unfold tcr; ring_nf; exact le_refl _
  by_cases h2 : j = k + 1
  · subst h2; unfold tcr; ring_nf; exact le_refl _
  exact (tcr_pos hy hA hH k j h1 h2).le

theorem cotR1 {X Y A H : ℝ} (hH : 0 < H) : (Y * (A / H) < X) ↔ 0 < H * X - A * Y := by
  rw [← mul_div_assoc, div_lt_iff₀ hH, sub_pos, mul_comm Y A, mul_comm H X]

theorem cotR2 {X Y A H B : ℝ} (hH : 0 < H) : (X < B - Y * (A / H)) ↔ 0 < (-A) * Y - H * (X - B) := by
  rw [← mul_div_assoc, lt_sub_comm, div_lt_iff₀ hH]
  have e : (-A) * Y - H * (X - B) = (B - X) * H - Y * A := by ring
  rw [e, sub_pos]

theorem cotR1' {X Y A H : ℝ} (hH : 0 < H) : (Y * (A / H) ≤ X) ↔ 0 ≤ H * X - A * Y := by
  rw [← mul_div_assoc, div_le_iff₀ hH, sub_nonneg, mul_comm Y A, mul_comm H X]

theorem cotR2' {X Y A H B : ℝ} (hH : 0 < H) : (X ≤ B - Y * (A / H)) ↔ 0 ≤ (-A) * Y - H * (X - B) := by
  rw [← mul_div_assoc, le_sub_comm, div_le_iff₀ hH]
  have e : (-A) * Y - H * (X - B) = (B - X) * H - Y * A := by ring
  rw [e, sub_nonneg]

end Erdos634.Draft.Wk104
