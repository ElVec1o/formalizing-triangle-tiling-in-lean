import Erdos634.Draft.Wk63H

/-!
# Wk63I: DCG 19 Theorem 3, Case II: the junctions of the loop of `D` (atom T3-2c, part 8)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3, Case II.
`adjS m0` (three consecutive vertices `Sv m0, Sv (m0+1), Sv (m0+2)`, `1 <= m0`, `m0 + 2 <= 2h`), `adjSQ` (`Sv (2h-1), Sv (2h), Qv K`), `adj_base_l` (at `Sv 1`), `adj_QK` (at `Qv K`), `adj_Q0` (at `Qv 0`), `adj_S0` (at `Sv 0`).
-/

namespace Erdos634.Draft.Wk63

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk50 Erdos634.Draft.Wk51 Erdos634.Draft.Wk53
open Erdos634.Draft.Wk61 Real FanDat

section
variable {h : ℕ} {c l γ : ℝ} (H : DD h γ l c) {u : Plane} (hu : ‖u‖ = 1) (O : Plane)
include H hu

theorem NN2_pos : 0 < NN2 c l γ := by
  unfold NN2
  have := H.cos_pos'; have := H.hl; have := H.hcl
  have : 0 < c := by linarith
  positivity

theorem adjS {m0 : ℕ} (h1 : 1 ≤ m0) (h2 : m0 + 2 ≤ 2 * h) :
    segment ℝ (pS O u c l γ m0) (pS O u c l γ (m0 + 1)) ∩ segment ℝ (pS O u c l γ (m0 + 1)) (pS O u c l γ (m0 + 2)) = {pS O u c l γ (m0 + 1)} := by
  have hN := NN2_pos H hu
  have hr := pow_pos H.rho_pos (m0 + 1 + m0)
  have hr' := pow_pos H.rho_pos (m0 + 1 + (m0 + 2))
  have hs := H.sin_g
  have c1 := CR_eq c l γ (m0 + 1) m0
  have c2 := CR_eq c l γ (m0 + 1) (m0 + 2)
  have e1 : ((m0 : ℕ) : ℝ) - ((m0 + 1 : ℕ) : ℝ) = -1 := by push_cast; ring
  have e2 : (((m0 + 2 : ℕ) : ℝ)) - ((m0 + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
  rw [e1, neg_one_mul, Real.sin_neg] at c1
  rw [e2, one_mul] at c2
  refine adj_via hu O (a := MY c l γ (m0 + 1)) (b := MX c l γ (m0 + 1)) (c0 := -(MX c l γ (m0 + 1) * (l * Real.sin γ))) ?_ ?_
  · unfold lin Sv; simp only; ring
  · unfold lin Sv
    simp only
    nlinarith [mul_pos (mul_pos hr hN) hs, mul_pos (mul_pos hr' hN) hs]

theorem MY_2h_neg : MY c l γ (2 * h) < 0 := by
  have e : MY c l γ (2 * h) = rho c l γ ^ (2 * h) * DD.SV c l γ (2 * h) := by
    have := DD.FF_eq_rho_SV c l γ (2 * h); unfold FF MY DD.SV at *; linarith [this]
  rw [e]
  have := H.SV_neg (t := 2 * h) (by have := H.hh; omega) le_rfl
  have := pow_pos H.rho_pos (2 * h)
  nlinarith

theorem adjSQ :
    segment ℝ (pS O u c l γ (2 * h - 1)) (pS O u c l γ (2 * h)) ∩ segment ℝ (pS O u c l γ (2 * h)) (pQ O u c l γ (2 * h + 1)) = {pS O u c l γ (2 * h)} := by
  have hh := H.hh
  have hN := NN2_pos H hu
  obtain ⟨m0, hm0⟩ : ∃ m0, 2 * h = m0 + 1 := ⟨2 * h - 1, by omega⟩
  have hr := pow_pos H.rho_pos (m0 + 1 + m0)
  have hs := H.sin_g
  have c1 := CR_eq c l γ (m0 + 1) m0
  have e1 : ((m0 : ℕ) : ℝ) - ((m0 + 1 : ℕ) : ℝ) = -1 := by push_cast; ring
  rw [e1, neg_one_mul, Real.sin_neg] at c1
  have hMY := MY_2h_neg H hu
  rw [hm0] at hMY
  have hrb := rb_pos H (2 * h + 1)
  have hm : 2 * h - 1 = m0 := by omega
  have e : pS O u c l γ (2 * h) = pS O u c l γ (m0 + 1) := by rw [hm0]
  rw [hm, e]
  refine adj_via hu O (a := MY c l γ (m0 + 1)) (b := MX c l γ (m0 + 1)) (c0 := -(MX c l γ (m0 + 1) * (l * Real.sin γ))) ?_ ?_
  · unfold lin Sv; simp only; ring
  · have q1 : lin (MY c l γ (m0 + 1)) (MX c l γ (m0 + 1)) (-(MX c l γ (m0 + 1) * (l * Real.sin γ))) (Qv c l γ (2 * h + 1)).1 (Qv c l γ (2 * h + 1)).2 < 0 := by
      unfold lin
      rw [QvK_x H, QvK_y H]
      nlinarith [mul_pos hrb (neg_pos.2 hMY)]
    have q2 : 0 < lin (MY c l γ (m0 + 1)) (MX c l γ (m0 + 1)) (-(MX c l γ (m0 + 1) * (l * Real.sin γ))) (Sv c l γ m0).1 (Sv c l γ m0).2 := by
      unfold lin Sv; simp only
      nlinarith [mul_pos (mul_pos hr hN) hs]
    nlinarith

theorem adj_base_l :
    segment ℝ (pS O u c l γ 0) (pS O u c l γ 1) ∩ segment ℝ (pS O u c l γ 1) (pS O u c l γ 2) = {pS O u c l γ 1} := by
  have := H.hh
  have y2 := Sv_y_pos H (m := 2) le_rfl (by omega)
  exact adj_line_l hu O (a := 0) (b := 1) (c0 := 0) (by unfold lin; simpa using Sv0_y H) (by unfold lin; simpa using Sv1_y H)
    (by unfold lin; simp; exact y2.ne')

theorem adj_QK :
    segment ℝ (pS O u c l γ (2 * h)) (pQ O u c l γ (2 * h + 1)) ∩ segment ℝ (pQ O u c l γ (2 * h + 1)) (pQ O u c l γ 0) = {pQ O u c l γ (2 * h + 1)} := by
  have := H.hh
  have hMY := MY_2h_neg H hu
  have e : lin 0 1 (-(l * Real.sin γ)) (Sv c l γ (2 * h)).1 (Sv c l γ (2 * h)).2 = -MY c l γ (2 * h) := by
    unfold lin Sv; simp only; ring
  exact adj_line_r hu O (a := 0) (b := 1) (c0 := -(l * Real.sin γ))
    (by rw [e]; exact (neg_pos.2 hMY).ne') (by unfold lin; simp [QvK_y H]) (by unfold lin; simp [Qv0_y H])

theorem adj_Q0 :
    segment ℝ (pQ O u c l γ (2 * h + 1)) (pQ O u c l γ 0) ∩ segment ℝ (pQ O u c l γ 0) (pS O u c l γ 0) = {pQ O u c l γ 0} := by
  have e : lin 0 1 (-(l * Real.sin γ)) (Sv c l γ 0).1 (Sv c l γ 0).2 = -(l * Real.sin γ) := by
    unfold lin; rw [Sv0_y H]; ring
  exact adj_line_l hu O (a := 0) (b := 1) (c0 := -(l * Real.sin γ)) (by unfold lin; simp [QvK_y H]) (by unfold lin; simp [Qv0_y H])
    (by rw [e]; exact neg_ne_zero.2 (ls_pos H).ne')

theorem adj_S0 :
    segment ℝ (pQ O u c l γ 0) (pS O u c l γ 0) ∩ segment ℝ (pS O u c l γ 0) (pS O u c l γ 1) = {pS O u c l γ 0} := by
  have e : lin 0 1 0 (Qv c l γ 0).1 (Qv c l γ 0).2 = l * Real.sin γ := by
    unfold lin; rw [Qv0_y H]; ring
  exact adj_line_r hu O (a := 0) (b := 1) (c0 := 0) (by rw [e]; exact (ls_pos H).ne') (by unfold lin; simpa using Sv0_y H)
    (by unfold lin; simpa using Sv1_y H)

end

end Erdos634.Draft.Wk63
