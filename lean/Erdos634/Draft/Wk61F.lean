import Erdos634.Draft.Wk61E

/-!
# Wk61F: DCG 19 Theorem 3, Case I fan: the picture-plane region identity `C = union of the k trapezoids T_m` (atom T3-2b, part 6, pure real inequalities)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3, Case I.
`InTrap m x y`: the picture point `(x, y)` lies in `T_{m+1} = w^m T_1` (rotate by `-m gamma`: `q1 = cos(m gamma) x + sin(m gamma) y`, `q2 = cos(m gamma) y - sin(m gamma) x`, `(q1, q2)` in `trapCoords (cot gamma) (rho^m b) (rho^m l sin gamma)`).
* `carrier_inTrap` (sector argument): every point satisfying all `k + 2` half-plane inequalities `NN i <= RR i` lies in some `T_{m+1}`, `m <= k - 1`;
* `inTrap_le`: every point of every `T_{m+1}` satisfies all of them (four corners by `trap_lin_le`; the corners `s_j = w^j b` by `S_le`, the vertex `o_{m+1}` by `NN_le`);
* `inTrap_sep`: `NN (m+2) <= 0` on `T_{m+1}` and `NN (m+2) >= 0` on `T_{n+1}`, `m < n` (separation of the sectors).
-/

namespace Erdos634.Draft.Wk61

open scoped Classical
open Erdos634.Draft.Wk38 (trapCoords cotR)
open Real FanDat

section
variable {k : ℕ} {γ l c : ℝ}

/-- a linear functional on the trapezoid is bounded by its values at the four corners -/
theorem trap_lin_le {q1 q2 s c' ct B H R : ℝ} (hq : (q1, q2) ∈ trapCoords ct B H) (hct : 0 ≤ ct) (hH : 0 < H)
    (hW : 0 < B - 2 * H * ct) (h1 : 0 ≤ R) (h2 : B * s ≤ R) (h3 : (B - H * ct) * s + H * c' ≤ R)
    (h4 : H * ct * s + H * c' ≤ R) : q1 * s + q2 * c' ≤ R := by
  obtain ⟨a0, a1, a2, a3⟩ := hq
  simp only at a0 a1 a2 a3
  have hW' : 0 < B - 2 * q2 * ct := by nlinarith
  have hD : 0 ≤ q1 - q2 * ct := by linarith
  have hE : 0 ≤ B - q1 - q2 * ct := by linarith
  have hHq : 0 ≤ H - q2 := by linarith
  have key : (B - 2 * q2 * ct) * H * (R - (q1 * s + q2 * c')) =
      (H - q2) * (B - q1 - q2 * ct) * (R - 0) + (H - q2) * (q1 - q2 * ct) * (R - B * s) +
      q2 * (q1 - q2 * ct) * (R - ((B - H * ct) * s + H * c')) + q2 * (B - q1 - q2 * ct) * (R - (H * ct * s + H * c')) := by
    ring
  have hpos : 0 ≤ (B - 2 * q2 * ct) * H * (R - (q1 * s + q2 * c')) := by
    rw [key]
    have t1 : 0 ≤ (H - q2) * (B - q1 - q2 * ct) * (R - 0) := mul_nonneg (mul_nonneg hHq hE) (by linarith)
    have t2 : 0 ≤ (H - q2) * (q1 - q2 * ct) * (R - B * s) := mul_nonneg (mul_nonneg hHq hD) (by linarith)
    have t3 : 0 ≤ q2 * (q1 - q2 * ct) * (R - ((B - H * ct) * s + H * c')) := mul_nonneg (mul_nonneg a0 hD) (by linarith)
    have t4 : 0 ≤ q2 * (B - q1 - q2 * ct) * (R - (H * ct * s + H * c')) := mul_nonneg (mul_nonneg a0 hE) (by linarith)
    linarith
  have hpp : 0 < (B - 2 * q2 * ct) * H := mul_pos hW' hH
  have := nonneg_of_mul_nonneg_right hpos hpp
  linarith

/-- `NN` in the rotated coordinates -/
theorem NN_rot (γ : ℝ) (i : ℕ) (θ x y : ℝ) :
    NN γ i x y = (Real.cos θ * x + Real.sin θ * y) * Real.sin (θ - th γ i) +
      (Real.cos θ * y - Real.sin θ * x) * Real.cos (θ - th γ i) := by
  unfold NN
  rw [Real.sin_sub, Real.cos_sub]
  have := Real.sin_sq_add_cos_sq θ
  linear_combination (-(y * Real.cos (th γ i) - x * Real.sin (th γ i))) * this

theorem NN_le_vertex (h : FanDat k γ l c) {i j : ℕ} (hi : i ≤ k + 1) (hj : j ≤ k + 1) :
    NN γ i (vx c l γ k j) (vy c l γ k j) ≤ RR c l γ k i := by
  by_cases h1 : j = i
  · subst h1; exact (edge_line h hi).le
  · by_cases h2 : j = nxt k i
    · subst h2
      have e2 := edge_line h hi
      have ex := edge_x h hi
      have ey := edge_y h hi
      unfold NN at e2 ⊢
      have : vy c l γ k (nxt k i) * Real.cos (th γ i) - vx c l γ k (nxt k i) * Real.sin (th γ i) =
          vy c l γ k i * Real.cos (th γ i) - vx c l γ k i * Real.sin (th γ i) := by
        have a : vy c l γ k (nxt k i) = vy c l γ k i - LL c l γ k i * Real.sin (th γ i) := by linarith
        have b : vx c l γ k (nxt k i) = vx c l γ k i - LL c l γ k i * Real.cos (th γ i) := by linarith
        rw [a, b]; ring
      linarith
    · exact (NN_lt h hi hj h1 h2).le

/-- the corners `s_j = w^j b` of the trapezoids satisfy every half-plane inequality -/
theorem S_le (h : FanDat k γ l c) {j i : ℕ} (hj : j ≤ k) (hi : i ≤ k + 1) :
    rho c l γ ^ j * bb c l γ * Real.sin (((j : ℝ) - i + 1) * γ) ≤ RR c l γ k i := by
  have hr := h.rho_pos; have hb := h.bb_pos; have hl := h.hl; have hs := h.sin_g
  rcases i with _ | m
  · simp only [RR]
    have e : (((j : ℝ) - ((0 : ℕ) : ℝ) + 1) * γ) = ((j : ℝ) + 1) * γ := by simp
    rw [e]
    have hG : GG c l γ j ≤ Real.sin γ := by
      rcases Nat.eq_zero_or_pos j with rfl | hp
      · rw [GG_zero]
      · rcases Nat.lt_or_ge (j + 1) (k + 1) with hlt | hge
        · exact (G_lt h hp (by omega)).le
        · have hjk : j = k := by omega
          subst hjk
          unfold GG
          have : ((j : ℝ) + 1) * γ = γ + Real.pi := by rw [← h.hγ]; ring
          rw [this, Real.sin_add_pi]
          nlinarith [pow_pos hr j]
    unfold GG at hG
    nlinarith [mul_le_mul_of_nonneg_left hG hb.le]
  · by_cases hm : m + 1 ≤ k
    · have hR : RR c l γ k (m + 1) = rho c l γ ^ m * (l * Real.sin γ) := by simp only [RR, if_pos hm]
      rw [hR]
      have hrb : rho c l γ ^ m * (l * Real.sin γ) = rho c l γ ^ (m + 1) * bb c l γ * Real.sin γ := by
        rw [pow_succ]
        linear_combination (-(rho c l γ ^ m * Real.sin γ)) * h.rho_b
      rcases Nat.lt_or_ge j (m + 1) with hlt | hge
      · obtain ⟨s, hs'⟩ : ∃ s, m = j + s := ⟨m - j, by omega⟩
        have e : (((j : ℝ) - ((m + 1 : ℕ) : ℝ) + 1) * γ) = -((s : ℝ) * γ) := by
          have : (m : ℝ) = j + s := by exact_mod_cast hs'
          push_cast; rw [this]; ring
        rw [e, Real.sin_neg]
        have a2 : 0 ≤ Real.sin ((s : ℝ) * γ) := h.sin_m_nonneg (by omega)
        have h1 : rho c l γ ^ j * bb c l γ * -Real.sin ((s : ℝ) * γ) ≤ 0 := by
          have := mul_nonneg (mul_nonneg (pow_pos hr j).le hb.le) a2
          linarith
        have h2 : 0 < rho c l γ ^ m * (l * Real.sin γ) := by positivity
        linarith
      · obtain ⟨t, rfl⟩ : ∃ t, j = m + 1 + t := ⟨j - (m + 1), by omega⟩
        have e : (((m + 1 + t : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) + 1) * γ = ((t : ℝ) + 1) * γ := by push_cast; ring
        rw [e]
        have hG : GG c l γ t ≤ Real.sin γ := by
          rcases Nat.eq_zero_or_pos t with rfl | hp
          · rw [GG_zero]
          · exact (G_lt h hp (by omega)).le
        unfold GG at hG
        rw [hrb, pow_add]
        have := mul_le_mul_of_nonneg_left hG (show 0 ≤ rho c l γ ^ (m + 1) * bb c l γ by positivity)
        nlinarith [this]
    · have hk1 : m = k := by omega
      subst hk1
      have hR : RR c l γ m (m + 1) = 0 := by simp only [RR, if_neg hm]
      rw [hR]
      have e : (((j : ℝ) - ((m + 1 : ℕ) : ℝ) + 1) * γ) = (j : ℝ) * γ - Real.pi := by
        rw [← h.hγ]; push_cast; ring
      rw [e, Real.sin_sub_pi]
      have a2 : 0 ≤ Real.sin ((j : ℝ) * γ) := h.sin_m_nonneg hj
      have := mul_nonneg (mul_nonneg (pow_pos hr j).le hb.le) a2
      nlinarith

theorem RR_nonneg (h : FanDat k γ l c) {i : ℕ} (hi : i ≤ k + 1) : 0 ≤ RR c l γ k i := by
  by_cases hik : i ≤ k
  · exact (RR_pos h hik).le
  · have : i = k + 1 := by omega
    subst this
    rcases k with _ | k'
    · simp [RR]
    · simp only [RR, if_neg (show ¬ (k' + 1 + 1 ≤ k' + 1) by omega)]; exact le_rfl

/-- `(x, y)` lies in `T_{m+1}` -/
def InTrap (c l γ : ℝ) (m : ℕ) (x y : ℝ) : Prop :=
  (Real.cos ((m : ℝ) * γ) * x + Real.sin ((m : ℝ) * γ) * y, Real.cos ((m : ℝ) * γ) * y - Real.sin ((m : ℝ) * γ) * x) ∈
    trapCoords (cotR γ) (rho c l γ ^ m * bb c l γ) (rho c l γ ^ m * (l * Real.sin γ))

theorem NN_succ_eq (γ : ℝ) (m : ℕ) (x y : ℝ) :
    NN γ (m + 1) x y = Real.cos ((m : ℝ) * γ) * y - Real.sin ((m : ℝ) * γ) * x := by
  unfold NN; rw [th_succ]; ring

theorem NN_succ2_eq (γ : ℝ) (m : ℕ) (x y : ℝ) :
    NN γ (m + 2) x y = Real.cos γ * (Real.cos ((m : ℝ) * γ) * y - Real.sin ((m : ℝ) * γ) * x) -
      Real.sin γ * (Real.cos ((m : ℝ) * γ) * x + Real.sin ((m : ℝ) * γ) * y) := by
  unfold NN
  have : th γ (m + 2) = (m : ℝ) * γ + γ := by unfold th; push_cast; ring
  rw [this, Real.cos_add, Real.sin_add]; ring

theorem NN_pred_eq (γ : ℝ) (m : ℕ) (x y : ℝ) :
    NN γ m x y = Real.cos γ * (Real.cos ((m : ℝ) * γ) * y - Real.sin ((m : ℝ) * γ) * x) +
      Real.sin γ * (Real.cos ((m : ℝ) * γ) * x + Real.sin ((m : ℝ) * γ) * y) := by
  unfold NN
  have : th γ m = (m : ℝ) * γ - γ := by unfold th; ring
  rw [this, Real.cos_sub, Real.sin_sub]; ring

theorem cot_mul (h : FanDat k γ l c) (t : ℝ) : t * Real.sin γ * cotR γ = t * Real.cos γ := by
  have := h.sin_g.ne'
  unfold cotR; field_simp

theorem inTrap_le (h : FanDat k γ l c) {m : ℕ} (hm : m + 1 ≤ k) {x y : ℝ} (hT : InTrap c l γ m x y) :
    ∀ i : ℕ, i ≤ k + 1 → NN γ i x y ≤ RR c l γ k i := by
  intro i hi
  have hr := h.rho_pos; have hb := h.bb_pos; have hl := h.hl; have hs := h.sin_g; have hc := h.hc
  have hrm : 0 < rho c l γ ^ m := pow_pos hr m
  rw [NN_rot γ i ((m : ℝ) * γ) x y]
  have hct : 0 ≤ cotR γ := by
    unfold cotR; exact div_nonneg (by linarith [h.cos_ge]) hs.le
  have hH : 0 < rho c l γ ^ m * (l * Real.sin γ) := by positivity
  have hW : 0 < rho c l γ ^ m * bb c l γ - 2 * (rho c l γ ^ m * (l * Real.sin γ)) * cotR γ := by
    have := cot_mul h (rho c l γ ^ m * l)
    have e : 2 * (rho c l γ ^ m * (l * Real.sin γ)) * cotR γ = 2 * (rho c l γ ^ m * l * Real.cos γ) := by
      rw [← this]; ring
    rw [e]
    have : rho c l γ ^ m * bb c l γ - 2 * (rho c l γ ^ m * l * Real.cos γ) = rho c l γ ^ m * c := by
      unfold bb; ring
    rw [this]; positivity
  have hψ : (m : ℝ) * γ - th γ i = (((m : ℝ) - i + 1) * γ) := by unfold th; ring
  have hψ1 : (m : ℝ) * γ - th γ i + γ = ((((m + 1 : ℕ) : ℝ) - i + 1) * γ) := by unfold th; push_cast; ring
  set ψ := (m : ℝ) * γ - th γ i with hψdef
  have hrb := h.rho_b
  have hm1 : m ≤ k := by omega
  have hS2 : rho c l γ ^ m * bb c l γ * Real.sin ψ ≤ RR c l γ k i := by
    have := S_le h hm1 hi
    rwa [hψ]
  have hS4 : rho c l γ ^ (m + 1) * bb c l γ * Real.sin (ψ + γ) ≤ RR c l γ k i := by
    have := S_le h (j := m + 1) hm hi
    rw [hψ1.symm] at this
    exact this
  have hV : NN γ i (vx c l γ k (m + 1)) (vy c l γ k (m + 1)) ≤ RR c l γ k i :=
    NN_le_vertex h hi (by omega)
  have hVe : NN γ i (vx c l γ k (m + 1)) (vy c l γ k (m + 1)) =
      rho c l γ ^ m * (c * Real.sin ψ + l * Real.sin (ψ + γ)) := by
    simp only [vx, vy, if_pos hm]
    unfold NN
    have := NN_MM c l γ (th γ i) m
    have e1 : (m : ℝ) * γ - th γ i = ψ := rfl
    have e2 : ((m : ℝ) + 1) * γ - th γ i = ψ + γ := by rw [hψdef]; ring
    rw [e1, e2] at this
    exact this
  refine trap_lin_le hT hct hH hW (RR_nonneg h hi) ?_ ?_ ?_
  · exact hS2
  · have e : (rho c l γ ^ m * bb c l γ - rho c l γ ^ m * (l * Real.sin γ) * cotR γ) * Real.sin ψ +
        rho c l γ ^ m * (l * Real.sin γ) * Real.cos ψ = rho c l γ ^ m * (c * Real.sin ψ + l * Real.sin (ψ + γ)) := by
      have := cot_mul h (rho c l γ ^ m * l)
      have e1 : rho c l γ ^ m * (l * Real.sin γ) * cotR γ = rho c l γ ^ m * l * Real.cos γ := by rw [← this]; ring
      rw [e1, Real.sin_add]; unfold bb; ring
    rw [e]; linarith
  · have e : rho c l γ ^ m * (l * Real.sin γ) * cotR γ * Real.sin ψ + rho c l γ ^ m * (l * Real.sin γ) * Real.cos ψ =
        rho c l γ ^ (m + 1) * bb c l γ * Real.sin (ψ + γ) := by
      have := cot_mul h (rho c l γ ^ m * l)
      have e1 : rho c l γ ^ m * (l * Real.sin γ) * cotR γ = rho c l γ ^ m * l * Real.cos γ := by rw [← this]; ring
      rw [e1, Real.sin_add, pow_succ]
      linear_combination (rho c l γ ^ m * (Real.sin ψ * Real.cos γ + Real.cos ψ * Real.sin γ)) * (-hrb)
    rw [e]; exact hS4

end

end Erdos634.Draft.Wk61
