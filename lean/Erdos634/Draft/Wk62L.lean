import Erdos634.Draft.Wk62K
import Erdos634.Draft.Wk53L

/-!
# Wk62L: DCG 19 Theorem 3, Case I: the interior angles of `A'` at the new vertices, in the loop of `C` (atom T3-3e, part 1)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3, Case I.
`ang_dir`: the interior angle at `V` of the corner from the direction `a` (towards `p`) to the direction `b` (towards `q`) in the clockwise frame `(u, vv u)` is `alpha` when `cos alpha = cos (a - b)`, `sin alpha = sin (b - a)`.
For the fan `C` (vertices `c_i = vNP (CL ..) i`, frame coordinates `(-vx i, vy i)`, edge `i` of frame direction `-th_i`, length `LL i`):
* `corner_mid`: at `o_j` (`c_{m+1}`, `1 <= m + 1 <= k`), between `c_{m+2}` and `c_m`: `pi + gamma` (`= 2 pi - delta`, the reflex corner of `A'`);
* `corner_Q`: at `Q = c_{k+1}`, between a point of the side `O + d u` and `c_k`: `gamma`;
* `corner_P2`: at `P_2 = c_0`, between `c_1` and a point `O - d u` of the side: `pi - gamma` (`= delta`).
-/

namespace Erdos634.Draft.Wk62

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk50 Erdos634.Draft.Wk51 Erdos634.Draft.Wk53
open Erdos634.Draft.Wk61 Real FanDat

theorem ang_dir {u : Plane} (hu : ‖u‖ = 1) (O : Plane) {X Y Xp Yp Xq Yq s t a b α : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hXp : Xp - X = s * Real.cos a) (hYp : Yp - Y = s * Real.sin a)
    (hXq : Xq - X = t * Real.cos b) (hYq : Yq - Y = t * Real.sin b)
    (hα0 : 0 < α) (hα1 : α < 2 * Real.pi) (hc : Real.cos α = Real.cos (a - b)) (hsn : Real.sin α = Real.sin (b - a)) :
    intAngle3 (fpt O u Xp Yp) (fpt O u X Y) (fpt O u Xq Yq) = α := by
  have e1 : fpt O u Xp Yp = fpt O u X Y + s • (Real.cos a • u + Real.sin a • vv u) := by
    unfold fpt
    have h1 : Xp = X + s * Real.cos a := by linarith
    have h2 : Yp = Y + s * Real.sin a := by linarith
    rw [h1, h2]; module
  have e2 : fpt O u Xq Yq = fpt O u X Y + t • (Real.cos b • u + Real.sin b • vv u) := by
    unfold fpt
    have h1 : Xq = X + t * Real.cos b := by linarith
    have h2 : Yq = Y + t * Real.sin b := by linarith
    rw [h1, h2]; module
  rw [e1, e2]
  refine corner_frame_u hu _ hs ht (Real.cos_sq_add_sin_sq a) (Real.cos_sq_add_sin_sq b) hα0 hα1 ?_ ?_
  · rw [hc, Real.cos_sub]
  · rw [hsn, Real.sin_sub]; ring

section
variable {k : ℕ} {γ l c : ℝ}

theorem th_step (γ : ℝ) (m : ℕ) : th γ (m + 1) = th γ m + γ := by unfold th; push_cast; ring

theorem LL_zero (c l γ : ℝ) (k : ℕ) : LL c l γ k 0 = l := rfl

theorem frame_ex (h : FanDat k γ l c) {i : ℕ} (hi : i ≤ k + 1) :
    (-vx c l γ k (nxt k i)) - (-vx c l γ k i) = LL c l γ k i * Real.cos (th γ i) := by
  have := edge_x h hi; linarith

theorem frame_ey (h : FanDat k γ l c) {i : ℕ} (hi : i ≤ k + 1) :
    vy c l γ k (nxt k i) - vy c l γ k i = -(LL c l γ k i * Real.sin (th γ i)) := by
  have := edge_y h hi; linarith

theorem corner_mid (h : FanDat k γ l c) {u : Plane} (hu : ‖u‖ = 1) (O : Plane) {m : ℕ} (hm : m + 1 ≤ k) :
    intAngle3 (vNP (CL h hu O) (m + 2)) (vNP (CL h hu O) (m + 1)) (vNP (CL h hu O) m) = Real.pi + γ := by
  rw [vtx_pt h hu O (by omega), vtx_pt h hu O (by omega), vtx_pt h hu O (by omega)]
  have n1 : nxt k (m + 1) = m + 2 := by unfold nxt; split_ifs <;> omega
  have n2 : nxt k m = m + 1 := by unfold nxt; split_ifs <;> omega
  have e1 := frame_ex h (i := m + 1) (by omega)
  have e2 := frame_ey h (i := m + 1) (by omega)
  have e3 := frame_ex h (i := m) (by omega)
  have e4 := frame_ey h (i := m) (by omega)
  rw [n1] at e1 e2
  rw [n2] at e3 e4
  have t1 := th_step γ m
  have hg0 := h.gpos
  have hg1 : γ < Real.pi := by linarith [h.g3, Real.pi_pos]
  refine ang_dir hu O (s := LL c l γ k (m + 1)) (t := LL c l γ k m) (a := -th γ (m + 1)) (b := Real.pi - th γ m)
    (LL_pos h (by omega)) (LL_pos h (by omega)) ?_ ?_ ?_ ?_ (by linarith [Real.pi_pos]) (by linarith) ?_ ?_
  · rw [Real.cos_neg]; exact e1
  · rw [Real.sin_neg]; linarith
  · rw [Real.cos_pi_sub]; linarith
  · rw [Real.sin_pi_sub]; linarith
  · have : -th γ (m + 1) - (Real.pi - th γ m) = -(γ + Real.pi) := by rw [t1]; ring
    rw [this, Real.cos_neg, Real.cos_add_pi, add_comm Real.pi γ, Real.cos_add_pi]
  · have : Real.pi - th γ m - -th γ (m + 1) = Real.pi + γ := by rw [t1]; ring
    rw [this]

theorem corner_Q (h : FanDat k γ l c) {u : Plane} (hu : ‖u‖ = 1) (O : Plane) {d : ℝ} (hrb : rho c l γ ^ k * bb c l γ < d) :
    intAngle3 (fpt O u d 0) (vNP (CL h hu O) (k + 1)) (vNP (CL h hu O) k) = γ := by
  rw [vtx_pt h hu O le_rfl, vtx_pt h hu O (by omega)]
  have n1 : nxt k k = k + 1 := by unfold nxt; split_ifs <;> omega
  have e1 := frame_ex h (i := k) (by omega)
  have e2 := frame_ey h (i := k) (by omega)
  rw [n1] at e1 e2
  have hth : th γ k = Real.pi - γ := by unfold th; rw [sub_mul, h.hγ]; ring
  rw [hth, Real.cos_pi_sub] at e1
  rw [hth, Real.sin_pi_sub] at e2
  have hg0 := h.gpos
  have hg1 : γ < Real.pi := by linarith [h.g3, Real.pi_pos]
  have hq := rhob_pos h
  refine ang_dir hu O (s := d - -vx c l γ k (k + 1)) (t := LL c l γ k k) (a := 0) (b := γ) ?_ (LL_pos h (by omega)) ?_ ?_ ?_ ?_
    hg0 (by linarith [Real.pi_pos]) ?_ ?_
  · rw [vx_last, neg_neg]; exact sub_pos.mpr hrb
  · rw [Real.cos_zero]; ring
  · rw [Real.sin_zero, vy_last]; ring
  · linarith
  · linarith
  · rw [zero_sub, Real.cos_neg]
  · rw [sub_zero]

theorem corner_P2 (h : FanDat k γ l c) {u : Plane} (hu : ‖u‖ = 1) (O : Plane) {d : ℝ} (hb : bb c l γ < d) :
    intAngle3 (vNP (CL h hu O) 1) (vNP (CL h hu O) 0) (fpt O u (-d) 0) = Real.pi - γ := by
  rw [vtx_pt h hu O (by omega), vtx_pt h hu O (by omega)]
  have n1 : nxt k 0 = 1 := by unfold nxt; split_ifs <;> omega
  have e1 := frame_ex h (i := 0) (by omega)
  have e2 := frame_ey h (i := 0) (by omega)
  rw [n1] at e1 e2
  rw [th_zero, Real.cos_neg, LL_zero] at e1
  rw [th_zero, Real.sin_neg, LL_zero] at e2
  have hg0 := h.gpos
  have hg1 : γ < Real.pi := by linarith [h.g3, Real.pi_pos]
  refine ang_dir hu O (s := l) (t := d - bb c l γ) (a := γ) (b := Real.pi) h.hl (sub_pos.mpr hb) ?_ ?_ ?_ ?_
    (by linarith) (by linarith [Real.pi_pos]) ?_ ?_
  · exact e1
  · rw [vy_zero] at e2 ⊢; linarith
  · rw [vx_zero, Real.cos_pi]; ring
  · rw [vy_zero, Real.sin_pi]; ring
  · rw [Real.cos_pi_sub, Real.cos_sub_pi]
  · rfl

end

end Erdos634.Draft.Wk62
