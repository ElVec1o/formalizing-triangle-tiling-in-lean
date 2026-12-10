import Erdos634.Draft.Wk63D

/-!
# Wk63E: DCG 19 Theorem 3, Case II: signs of the separating functionals and the separation of two short-base edges of `D` (atom T3-2c, part 4)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3, Case II.
`gSa_neg/pos`, `gSb_neg/pos` (vertices `Sv m`, shift `j <= m` resp. `m < j`), `gQa_*`, `gQb_*` (vertices `Qv m`): sign of `gj j` from the position of `(m - j) gamma` modulo `2 pi`;
`sepSS`: two non-adjacent edges `[Sv m, Sv (m+1)]`, `[Sv m', Sv (m'+1)]` with `1 <= m`, `m + 2 <= m'`, `m' + 1 <= 2h` are disjoint (the line through the centre along the ray `m + 2`, resp. `m`).
-/

namespace Erdos634.Draft.Wk63

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk50 Erdos634.Draft.Wk51 Erdos634.Draft.Wk53
open Erdos634.Draft.Wk61 Real FanDat

section
variable {h : ℕ} {c l γ : ℝ} (H : DD h γ l c)
include H

theorem gSa_neg {m j : ℕ} (hjm : j ≤ m) (ht : m - j + 1 ≤ h) : gj l γ j (Sv c l γ m).1 (Sv c l γ m).2 < 0 := by
  rw [gS_ge c l γ hjm]
  have := H.SV_pos ht; have := pow_pos H.rho_pos m
  nlinarith

theorem gSa_pos {m j : ℕ} (hjm : j ≤ m) (h1 : h + 1 ≤ m - j) (h2 : m - j ≤ 2 * h) : 0 < gj l γ j (Sv c l γ m).1 (Sv c l γ m).2 := by
  rw [gS_ge c l γ hjm]
  have := H.SV_neg h1 h2; have := pow_pos H.rho_pos m
  nlinarith

theorem gSb_neg {m j : ℕ} (hmj : m < j) (hjK : j ≤ m + (2 * h + 1)) (ht : m + (2 * h + 1) - j + 1 ≤ h) :
    gj l γ j (Sv c l γ m).1 (Sv c l γ m).2 < 0 := by
  rw [gS_lt H hmj hjK]
  have := H.SV_pos ht; have := pow_pos H.rho_pos m
  nlinarith

theorem gSb_pos {m j : ℕ} (hmj : m < j) (hjK : j ≤ m + (2 * h + 1)) (h1 : h + 1 ≤ m + (2 * h + 1) - j) (h2 : m + (2 * h + 1) - j ≤ 2 * h) :
    0 < gj l γ j (Sv c l γ m).1 (Sv c l γ m).2 := by
  rw [gS_lt H hmj hjK]
  have := H.SV_neg h1 h2; have := pow_pos H.rho_pos m
  nlinarith

theorem rb_pos (m : ℕ) : 0 < rho c l γ ^ m * bb c l γ := mul_pos (pow_pos H.rho_pos m) H.bb_pos

theorem gQa_neg {m j : ℕ} (hjm : j ≤ m) (h1 : 1 ≤ m - j) (h2 : m - j ≤ h) : gj l γ j (Qv c l γ m).1 (Qv c l γ m).2 < 0 := by
  rw [gQ_ge c l γ hjm]
  have := H.sin_pos_t h1 h2; have := rb_pos H m
  nlinarith

theorem gQa_pos {m j : ℕ} (hjm : j ≤ m) (h1 : h + 1 ≤ m - j) (h2 : m - j ≤ 2 * h) : 0 < gj l γ j (Qv c l γ m).1 (Qv c l γ m).2 := by
  rw [gQ_ge c l γ hjm]
  have := H.sin_neg_t h1 h2; have := rb_pos H m
  nlinarith

theorem gQa_zero {m j : ℕ} (hjm : j ≤ m) (h0 : m - j = 0) : gj l γ j (Qv c l γ m).1 (Qv c l γ m).2 = 0 := by
  rw [gQ_ge c l γ hjm, h0]; simp

theorem gQb_neg {m j : ℕ} (hmj : m < j) (hjK : j ≤ m + (2 * h + 1)) (h1 : 1 ≤ m + (2 * h + 1) - j) (h2 : m + (2 * h + 1) - j ≤ h) :
    gj l γ j (Qv c l γ m).1 (Qv c l γ m).2 < 0 := by
  rw [gQ_lt H hmj hjK]
  have := H.sin_pos_t h1 h2; have := rb_pos H m
  nlinarith

theorem gQb_pos {m j : ℕ} (hmj : m < j) (hjK : j ≤ m + (2 * h + 1)) (h1 : h + 1 ≤ m + (2 * h + 1) - j) (h2 : m + (2 * h + 1) - j ≤ 2 * h) :
    0 < gj l γ j (Qv c l γ m).1 (Qv c l γ m).2 := by
  rw [gQ_lt H hmj hjK]
  have := H.sin_neg_t h1 h2; have := rb_pos H m
  nlinarith

theorem gQb_zero {m j : ℕ} (hmj : m < j) (hjK : j ≤ m + (2 * h + 1)) (h0 : m + (2 * h + 1) - j = 0) :
    gj l γ j (Qv c l γ m).1 (Qv c l γ m).2 = 0 := by
  rw [gQ_lt H hmj hjK, h0]; simp

end

theorem sep_gj {u : Plane} (hu : ‖u‖ = 1) (O : Plane) (l γ : ℝ) (j : ℕ) {x1 y1 x2 y2 x3 y3 x4 y4 : ℝ}
    (h1 : gj l γ j x1 y1 ≤ 0) (h2 : gj l γ j x2 y2 ≤ 0) (h3 : 0 < gj l γ j x3 y3) (h4 : 0 < gj l γ j x4 y4) :
    Disjoint (segment ℝ (fpt O u x1 y1) (fpt O u x2 y2)) (segment ℝ (fpt O u x3 y3) (fpt O u x4 y4)) :=
  sep_disj hu O h1 h2 h3 h4

/-- the edge `[Sv m, Sv (m+1)]` -/
noncomputable def eS (O u : Plane) (c l γ : ℝ) (m : ℕ) : Set Plane :=
  segment ℝ (fpt O u (Sv c l γ m).1 (Sv c l γ m).2) (fpt O u (Sv c l γ (m + 1)).1 (Sv c l γ (m + 1)).2)

theorem sepSS {h : ℕ} {c l γ : ℝ} (H : DD h γ l c) {u : Plane} (hu : ‖u‖ = 1) (O : Plane) {m m' : ℕ} (hm : 1 ≤ m)
    (hmm : m + 2 ≤ m') (hm' : m' + 1 ≤ 2 * h) : Disjoint (eS O u c l γ m) (eS O u c l γ m') := by
  have hh := H.hh
  unfold eS
  by_cases hd : m' - m ≤ h
  · have a1 := gSb_pos H (m := m) (j := m + 2) (by omega) (by omega) (by omega) (by omega)
    have a2 := gSb_pos H (m := m + 1) (j := m + 2) (by omega) (by omega) (by omega) (by omega)
    have b1 := gSa_neg H (m := m') (j := m + 2) (by omega) (by omega)
    have b2 := gSa_neg H (m := m' + 1) (j := m + 2) (by omega) (by omega)
    exact (sep_gj hu O l γ (m + 2) b1.le b2.le a1 a2).symm
  · have a1 := gSa_neg H (m := m) (j := m) le_rfl (by omega)
    have a2 := gSa_neg H (m := m + 1) (j := m) (by omega) (by omega)
    have b1 := gSa_pos H (m := m') (j := m) (by omega) (by omega) (by omega)
    have b2 := gSa_pos H (m := m' + 1) (j := m) (by omega) (by omega) (by omega)
    exact sep_gj hu O l γ m a1.le a2.le b1 b2

end Erdos634.Draft.Wk63
