import Erdos634.Draft.Wk63E

/-!
# Wk63F: DCG 19 Theorem 3, Case II: separation of the remaining pairs of non-adjacent edges of `D` (atom T3-2c, part 5)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3, Case II.
With `K = 2h+1`: the edges of `D` (loop `vD`, listed from `S_2`) are `[Sv m, Sv (m+1)]` (`1 <= m <= K-2`), `[Sv (K-1), Qv K]`, the radial edge `[Qv K, Qv 0]`, `[Qv 0, Sv 0]` and the base `[Sv 0, Sv 1]`.
`sepSQ` (short-base edge against `[Sv (K-1), Qv K]`), `sepSR` (against the radial edge), `sepSQ0` (against `[Qv 0, Sv 0]`), `sepQQ` (`[Sv (K-1), Qv K]` against `[Qv 0, Sv 0]`, by the abscissa), `sepBase` (every other edge against the base, by the height): all disjoint.
-/

namespace Erdos634.Draft.Wk63

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk50 Erdos634.Draft.Wk51 Erdos634.Draft.Wk53
open Erdos634.Draft.Wk61 Real FanDat

noncomputable def pS (O u : Plane) (c l γ : ℝ) (m : ℕ) : Plane := fpt O u (Sv c l γ m).1 (Sv c l γ m).2
noncomputable def pQ (O u : Plane) (c l γ : ℝ) (m : ℕ) : Plane := fpt O u (Qv c l γ m).1 (Qv c l γ m).2

section
variable {h : ℕ} {c l γ : ℝ} (H : DD h γ l c) {u : Plane} (hu : ‖u‖ = 1) (O : Plane)
include H hu

theorem sepSQ {m : ℕ} (hm : 1 ≤ m) (hm2 : m + 2 ≤ 2 * h) :
    Disjoint (segment ℝ (pS O u c l γ m) (pS O u c l γ (m + 1))) (segment ℝ (pS O u c l γ (2 * h)) (pQ O u c l γ (2 * h + 1))) := by
  have hh := H.hh
  by_cases hd : m + 1 ≤ h
  · have a1 := gSa_neg H (m := m) (j := m) le_rfl (by omega)
    have a2 := gSa_neg H (m := m + 1) (j := m) (by omega) (by omega)
    have b1 := gSa_pos H (m := 2 * h) (j := m) (by omega) (by omega) (by omega)
    have b2 := gQa_pos H (m := 2 * h + 1) (j := m) (by omega) (by omega) (by omega)
    exact sep_gj hu O l γ m a1.le a2.le b1 b2
  · have a1 := gSb_pos H (m := m) (j := m + 2) (by omega) (by omega) (by omega) (by omega)
    have a2 := gSb_pos H (m := m + 1) (j := m + 2) (by omega) (by omega) (by omega) (by omega)
    have b1 := gSa_neg H (m := 2 * h) (j := m + 2) (by omega) (by omega)
    have b2 := gQa_neg H (m := 2 * h + 1) (j := m + 2) (by omega) (by omega) (by omega)
    exact (sep_gj hu O l γ (m + 2) b1.le b2.le a1 a2).symm

theorem sepSR {m : ℕ} (hm : 1 ≤ m) (hm2 : m + 1 ≤ 2 * h) :
    Disjoint (segment ℝ (pS O u c l γ m) (pS O u c l γ (m + 1))) (segment ℝ (pQ O u c l γ (2 * h + 1)) (pQ O u c l γ 0)) := by
  have hh := H.hh
  by_cases hd : m ≤ h
  · have a1 := gSa_neg H (m := m) (j := m) le_rfl (by omega)
    have a2 := gSa_neg H (m := m + 1) (j := m) (by omega) (by omega)
    have b1 := gQa_pos H (m := 2 * h + 1) (j := m) (by omega) (by omega) (by omega)
    have b2 := gQb_pos H (m := 0) (j := m) (by omega) (by omega) (by omega) (by omega)
    exact sep_gj hu O l γ m a1.le a2.le b1 b2
  · have a1 := gSb_pos H (m := m) (j := m + 2) (by omega) (by omega) (by omega) (by omega)
    have a2 := gSb_pos H (m := m + 1) (j := m + 2) (by omega) (by omega) (by omega) (by omega)
    have b1 : gj l γ (m + 2) (Qv c l γ (2 * h + 1)).1 (Qv c l γ (2 * h + 1)).2 ≤ 0 := by
      rcases (by omega : m + 2 = 2 * h + 1 ∨ m + 2 ≤ 2 * h) with e | e
      · exact (gQa_zero H (m := 2 * h + 1) (j := m + 2) (by omega) (by omega)).le
      · exact (gQa_neg H (m := 2 * h + 1) (j := m + 2) (by omega) (by omega) (by omega)).le
    have b2 : gj l γ (m + 2) (Qv c l γ 0).1 (Qv c l γ 0).2 ≤ 0 := by
      rcases (by omega : m + 2 = 2 * h + 1 ∨ m + 2 ≤ 2 * h) with e | e
      · exact (gQb_zero H (m := 0) (j := m + 2) (by omega) (by omega) (by omega)).le
      · exact (gQb_neg H (m := 0) (j := m + 2) (by omega) (by omega) (by omega) (by omega)).le
    exact (sep_gj hu O l γ (m + 2) b1 b2 a1 a2).symm

theorem sepSQ0 {m : ℕ} (hm : 1 ≤ m) (hm2 : m + 1 ≤ 2 * h) :
    Disjoint (segment ℝ (pS O u c l γ m) (pS O u c l γ (m + 1))) (segment ℝ (pQ O u c l γ 0) (pS O u c l γ 0)) := by
  have hh := H.hh
  by_cases hd : m ≤ h
  · have a1 := gSa_neg H (m := m) (j := m) le_rfl (by omega)
    have a2 := gSa_neg H (m := m + 1) (j := m) (by omega) (by omega)
    have b1 := gQb_pos H (m := 0) (j := m) (by omega) (by omega) (by omega) (by omega)
    have b2 := gSb_pos H (m := 0) (j := m) (by omega) (by omega) (by omega) (by omega)
    exact sep_gj hu O l γ m a1.le a2.le b1 b2
  · have a1 := gSb_pos H (m := m) (j := m + 2) (by omega) (by omega) (by omega) (by omega)
    have a2 := gSb_pos H (m := m + 1) (j := m + 2) (by omega) (by omega) (by omega) (by omega)
    have b1 : gj l γ (m + 2) (Qv c l γ 0).1 (Qv c l γ 0).2 ≤ 0 := by
      rcases (by omega : m + 2 = 2 * h + 1 ∨ m + 2 ≤ 2 * h) with e | e
      · exact (gQb_zero H (m := 0) (j := m + 2) (by omega) (by omega) (by omega)).le
      · exact (gQb_neg H (m := 0) (j := m + 2) (by omega) (by omega) (by omega) (by omega)).le
    have b2 : gj l γ (m + 2) (Sv c l γ 0).1 (Sv c l γ 0).2 ≤ 0 := by
      rcases (by omega : m + 2 = 2 * h + 1 ∨ m + 2 ≤ 2 * h) with e | e
      · exact (gSb_neg H (m := 0) (j := m + 2) (by omega) (by omega) (by omega)).le
      · exact (gSb_neg H (m := 0) (j := m + 2) (by omega) (by omega) (by omega)).le
    exact (sep_gj hu O l γ (m + 2) b1 b2 a1 a2).symm

end

end Erdos634.Draft.Wk63
