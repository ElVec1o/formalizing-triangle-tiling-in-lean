import Erdos634.Draft.Wk61A

/-!
# Wk61B: DCG 19 Theorem 3, Case I fan: the vertices of the convex `(k+2)`-gon `C` and the edge identities (atom T3-2b, part 2)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.
Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3, Case I.
Coordinates `(x, y)` (the complex plane picture: `T_1` has long base `[0, b]` on the real axis, legs `l`, angle `gamma`, short base `c`; `T_{i+1} = w T_i`, `w = rho e^{i gamma}`):
`vx i, vy i` for `0 <= i <= k+1`: `c_0 = (b, 0)`, `c_j = rho^(j-1) (c e^{i (j-1) gamma} + l e^{i j gamma})` (`1 <= j <= k`, the vertices `o_j`), `c_{k+1} = (-rho^k b, 0)` (the far end `Q`).
Edge `i` goes from `c_i` to `c_{nxt i}` (`nxt (k+1) = 0`); it lies on the line `NN i z = RR i` with `NN i z = y cos(th i) - x sin(th i)`, `th i = (i-1) gamma`, direction `-(cos, sin)(th i)`, length `LL i`:
* `edge_x`, `edge_y` (E1): `c_{nxt i} - c_i = -LL i (cos th, sin th)`;   `edge_line` (E2): `NN i (c_i) = RR i`;   `LL_pos`, `RR_pos`.
* `NN_lt` : for every vertex `j` other than the two ends of edge `i`: `NN i (c_j) < RR i` (strict convexity; this is where `F_lt`, `G_lt` of Wk61A enter).
* `conv_cross`: `0 < (x_{i+1} - x_i)(y_j - y_i) - (y_{i+1} - y_i)(x_j - x_i)` (the cross product of the edge with the vertex `j`).
-/

namespace Erdos634.Draft.Wk61

open Real FanDat

noncomputable def MX (c l γ : ℝ) (m : ℕ) : ℝ :=
  rho c l γ ^ m * (c * Real.cos ((m : ℝ) * γ) + l * Real.cos (((m : ℝ) + 1) * γ))
noncomputable def MY (c l γ : ℝ) (m : ℕ) : ℝ :=
  rho c l γ ^ m * (c * Real.sin ((m : ℝ) * γ) + l * Real.sin (((m : ℝ) + 1) * γ))

noncomputable def vx (c l γ : ℝ) (k : ℕ) : ℕ → ℝ
  | 0 => bb c l γ
  | (m + 1) => if m + 1 ≤ k then MX c l γ m else -(rho c l γ ^ k * bb c l γ)
noncomputable def vy (c l γ : ℝ) (k : ℕ) : ℕ → ℝ
  | 0 => 0
  | (m + 1) => if m + 1 ≤ k then MY c l γ m else 0

def nxt (k i : ℕ) : ℕ := if i = k + 1 then 0 else i + 1

noncomputable def th (γ : ℝ) (i : ℕ) : ℝ := ((i : ℝ) - 1) * γ

noncomputable def RR (c l γ : ℝ) (k : ℕ) : ℕ → ℝ
  | 0 => bb c l γ * Real.sin γ
  | (m + 1) => if m + 1 ≤ k then rho c l γ ^ m * (l * Real.sin γ) else 0

noncomputable def LL (c l γ : ℝ) (k : ℕ) : ℕ → ℝ
  | 0 => l
  | (m + 1) => if m + 1 < k then rho c l γ ^ m * (c + rho c l γ * l) else if m + 1 = k then rho c l γ ^ m * c
      else bb c l γ * (1 + rho c l γ ^ k)

noncomputable def NN (γ : ℝ) (i : ℕ) (x y : ℝ) : ℝ := y * Real.cos (th γ i) - x * Real.sin (th γ i)

theorem cos_rec (x g : ℝ) : Real.cos (x + g) = 2 * Real.cos g * Real.cos x - Real.cos (x - g) := by
  rw [Real.cos_add, Real.cos_sub]; ring

section
variable {k : ℕ} {γ l c : ℝ}

theorem MX_step (h : FanDat k γ l c) (m : ℕ) :
    MX c l γ (m + 1) - MX c l γ m = -(rho c l γ ^ m * (c + rho c l γ * l)) * Real.cos ((m : ℝ) * γ) := by
  unfold MX
  have hb : rho c l γ * (c + 2 * l * Real.cos γ) = l := h.rho_b
  have r1 := cos_rec (((m : ℝ) + 1) * γ) γ
  have e1 : ((m : ℝ) + 1) * γ + γ = (((m + 1 : ℕ) : ℝ) + 1) * γ := by push_cast; ring
  have e2 : ((m : ℝ) + 1) * γ - γ = (m : ℝ) * γ := by ring
  have e3 : (((m + 1 : ℕ) : ℝ)) * γ = ((m : ℝ) + 1) * γ := by push_cast; ring
  rw [e1, e2] at r1
  rw [e3, r1, pow_succ]
  linear_combination (rho c l γ ^ m * Real.cos (((m : ℝ) + 1) * γ)) * hb

theorem MY_step (h : FanDat k γ l c) (m : ℕ) :
    MY c l γ (m + 1) - MY c l γ m = -(rho c l γ ^ m * (c + rho c l γ * l)) * Real.sin ((m : ℝ) * γ) := by
  unfold MY
  have hb : rho c l γ * (c + 2 * l * Real.cos γ) = l := h.rho_b
  have r1 := sin_rec (((m : ℝ) + 1) * γ) γ
  have e1 : ((m : ℝ) + 1) * γ + γ = (((m + 1 : ℕ) : ℝ) + 1) * γ := by push_cast; ring
  have e2 : ((m : ℝ) + 1) * γ - γ = (m : ℝ) * γ := by ring
  have e3 : (((m + 1 : ℕ) : ℝ)) * γ = ((m : ℝ) + 1) * γ := by push_cast; ring
  rw [e1, e2] at r1
  rw [e3, r1, pow_succ]
  linear_combination (rho c l γ ^ m * Real.sin (((m : ℝ) + 1) * γ)) * hb

theorem MX_zero (c l γ : ℝ) : MX c l γ 0 = c + l * Real.cos γ := by unfold MX; simp
theorem MY_zero (c l γ : ℝ) : MY c l γ 0 = l * Real.sin γ := by unfold MY; simp

/-- at `m + 1 = k`: the last vertex `o_k` (uses `k gamma = pi`) -/
theorem MXY_last (h : FanDat k γ l c) {m : ℕ} (hm : m + 1 = k) :
    MX c l γ m = -(rho c l γ ^ m * (c * Real.cos γ + l)) ∧ MY c l γ m = rho c l γ ^ m * (c * Real.sin γ) := by
  have hg : ((m : ℝ) + 1) * γ = Real.pi := by rw [← h.hγ, ← hm]; push_cast; ring
  have hm' : (m : ℝ) * γ = Real.pi - γ := by linarith
  unfold MX MY
  rw [hm', hg, Real.cos_pi, Real.sin_pi, Real.cos_pi_sub, Real.sin_pi_sub]
  constructor <;> ring

theorem edge_x (h : FanDat k γ l c) {i : ℕ} (hi : i ≤ k + 1) :
    vx c l γ k (nxt k i) - vx c l γ k i = -LL c l γ k i * Real.cos (th γ i) := by
  have hb : rho c l γ * (c + 2 * l * Real.cos γ) = l := h.rho_b
  have hk3 := h.hk
  rcases i with _ | m
  · have hn : nxt k 0 = 1 := by unfold nxt; split_ifs <;> omega
    rw [hn]
    simp only [vx, LL, th]
    rw [if_pos (by omega), MX_zero]
    have : (((0 : ℕ) : ℝ) - 1) * γ = -γ := by simp
    rw [this, Real.cos_neg]
    unfold bb; ring
  · by_cases hmid : m + 1 < k
    · have hn : nxt k (m + 1) = m + 2 := by unfold nxt; split_ifs <;> omega
      rw [hn]
      simp only [vx, LL, th]
      rw [if_pos (by omega), if_pos (by omega), if_pos hmid]
      have : (((m + 1 : ℕ) : ℝ) - 1) * γ = (m : ℝ) * γ := by push_cast; ring
      rw [this, MX_step h m]
    · by_cases hlast : m + 1 = k
      · have hn : nxt k (m + 1) = m + 2 := by unfold nxt; split_ifs <;> omega
        rw [hn]
        obtain ⟨hx, _⟩ := MXY_last h hlast
        simp only [vx, LL, th]
        rw [if_neg (by omega), if_pos (by omega), if_neg hmid, if_pos hlast, hx]
        have : (((m + 1 : ℕ) : ℝ) - 1) * γ = (m : ℝ) * γ := by push_cast; ring
        rw [this]
        have hm' : (m : ℝ) * γ = Real.pi - γ := by
          have : ((m : ℝ) + 1) * γ = Real.pi := by rw [← h.hγ, ← hlast]; push_cast; ring
          linarith
        rw [hm', Real.cos_pi_sub]
        have hrb : rho c l γ ^ k * bb c l γ = rho c l γ ^ m * l := by
          rw [← hlast, pow_succ]
          have := h.rho_b
          linear_combination (rho c l γ ^ m) * this
        rw [hrb]; ring
      · have hk1 : m = k := by omega
        subst hk1
        have hn : nxt m (m + 1) = 0 := by unfold nxt; simp
        rw [hn]
        simp only [vx, LL, th]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        have : (((m + 1 : ℕ) : ℝ) - 1) * γ = (m : ℝ) * γ := by push_cast; ring
        rw [this, h.hγ, Real.cos_pi]
        ring

theorem edge_y (h : FanDat k γ l c) {i : ℕ} (hi : i ≤ k + 1) :
    vy c l γ k (nxt k i) - vy c l γ k i = -LL c l γ k i * Real.sin (th γ i) := by
  have hk3 := h.hk
  rcases i with _ | m
  · have hn : nxt k 0 = 1 := by unfold nxt; split_ifs <;> omega
    rw [hn]
    simp only [vy, LL, th]
    rw [if_pos (by omega), MY_zero]
    have : (((0 : ℕ) : ℝ) - 1) * γ = -γ := by simp
    rw [this, Real.sin_neg]
    ring
  · by_cases hmid : m + 1 < k
    · have hn : nxt k (m + 1) = m + 2 := by unfold nxt; split_ifs <;> omega
      rw [hn]
      simp only [vy, LL, th]
      rw [if_pos (by omega), if_pos (by omega), if_pos hmid]
      have : (((m + 1 : ℕ) : ℝ) - 1) * γ = (m : ℝ) * γ := by push_cast; ring
      rw [this, MY_step h m]
    · by_cases hlast : m + 1 = k
      · have hn : nxt k (m + 1) = m + 2 := by unfold nxt; split_ifs <;> omega
        rw [hn]
        obtain ⟨_, hy⟩ := MXY_last h hlast
        simp only [vy, LL, th]
        rw [if_neg (by omega), if_pos (by omega), if_neg hmid, if_pos hlast, hy]
        have : (((m + 1 : ℕ) : ℝ) - 1) * γ = (m : ℝ) * γ := by push_cast; ring
        rw [this]
        have hm' : (m : ℝ) * γ = Real.pi - γ := by
          have : ((m : ℝ) + 1) * γ = Real.pi := by rw [← h.hγ, ← hlast]; push_cast; ring
          linarith
        rw [hm', Real.sin_pi_sub]
        ring
      · have hk1 : m = k := by omega
        subst hk1
        have hn : nxt m (m + 1) = 0 := by unfold nxt; simp
        rw [hn]
        simp only [vy, LL, th]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        have : (((m + 1 : ℕ) : ℝ) - 1) * γ = (m : ℝ) * γ := by push_cast; ring
        rw [this, h.hγ, Real.sin_pi]
        ring

end

end Erdos634.Draft.Wk61
