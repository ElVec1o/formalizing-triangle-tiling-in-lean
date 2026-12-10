import Mathlib

/-!
# Wk61A: DCG 19 Theorem 3, Case I fan: the real inequalities behind the convexity of `C` (atom T3-2b, part 1)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.
Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3, Case I (the convex `(k+2)`-gon `C` formed by the `k` trapezoids `T_i`).
Data `FanDat k gamma l c`: `3 <= k`, `k gamma = pi`, legs `l > 0`, short base `c > 0` (so `T_1` has long base `b = c + 2 l cos gamma`, ratio `rho = l / b`).
The vertices of `C` are `c_0 = b`, `c_j = rho^(j-1) (c e^{i (j-1) gamma} + l e^{i j gamma})` (`1 <= j <= k`), `c_{k+1} = -rho^k b` (Wk61B).  Convexity reduces to the following inequalities:
* `F t = rho^t (l sin((t+1) gamma) + c sin(t gamma))`: `F 0 = F 1 = l sin gamma` and `F t < l sin gamma` for `2 <= t <= k` (`F_lt`),
* `G t = rho^t sin((t+1) gamma)`: `G t < sin gamma` for `1 <= t <= k - 1` (`G_lt`),
both by the three-term recurrence `S(t+2) = 2 rho cos gamma S(t+1) - rho^2 S(t)` and `1 - 2 rho cos gamma + rho^2 > 0` (`seq_dec`).
-/

namespace Erdos634.Draft.Wk61

open Real

/-- strictly decreasing from index `1` while the sequence is positive and the recurrence has `1 - A + r2 > 0` -/
theorem seq_dec (S : ℕ → ℝ) (A r2 : ℝ) (hrec : ∀ t, S (t + 2) = A * S (t + 1) - r2 * S t) (hκ : 0 < 1 - A + r2)
    (hr : 0 ≤ r2) (h01 : S 1 ≤ S 0) (n : ℕ) (hpos : ∀ t, 1 ≤ t → t ≤ n → 0 < S t) :
    ∀ t, 1 ≤ t → t ≤ n → S (t + 1) < S t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    intro hn
    have h1 := hpos 1 le_rfl hn
    have := hrec 0
    simp only [zero_add] at this
    nlinarith
  | succ t ht ih =>
    intro hn
    have h1 := hpos (t + 1) (by omega) hn
    have hlt := ih (by omega)
    have := hrec t
    nlinarith

theorem sin_rec (x g : ℝ) : Real.sin (x + g) = 2 * Real.cos g * Real.sin x - Real.sin (x - g) := by
  rw [Real.sin_add, Real.sin_sub]; ring

structure FanDat (k : ℕ) (γ l c : ℝ) : Prop where
  hk : 3 ≤ k
  hγ : (k : ℝ) * γ = Real.pi
  hl : 0 < l
  hc : 0 < c

namespace FanDat
variable {k : ℕ} {γ l c : ℝ}

theorem gpos (h : FanDat k γ l c) : 0 < γ := by
  have hk : (3 : ℝ) ≤ k := by exact_mod_cast h.hk
  by_contra hn
  push_neg at hn
  nlinarith [h.hγ, Real.pi_pos]

theorem g3 (h : FanDat k γ l c) : 3 * γ ≤ Real.pi := by
  have hk : (3 : ℝ) ≤ k := by exact_mod_cast h.hk
  have := h.gpos
  nlinarith [h.hγ]

theorem cos_ge (h : FanDat k γ l c) : 1 / 2 ≤ Real.cos γ := by
  have := h.gpos
  have h3 := h.g3
  have := Real.cos_le_cos_of_nonneg_of_le_pi this.le (by linarith [Real.pi_pos]) (show γ ≤ Real.pi / 3 by linarith)
  rw [Real.cos_pi_div_three] at this
  exact this

theorem sin_g (h : FanDat k γ l c) : 0 < Real.sin γ :=
  Real.sin_pos_of_pos_of_lt_pi h.gpos (by linarith [h.g3, Real.pi_pos])

/-- `b = c + 2 l cos gamma` -/
noncomputable def bb (c l γ : ℝ) : ℝ := c + 2 * l * Real.cos γ
/-- `rho = l / b` -/
noncomputable def rho (c l γ : ℝ) : ℝ := l / bb c l γ

theorem bb_pos (h : FanDat k γ l c) : 0 < bb c l γ := by
  unfold bb; have := h.cos_ge; have := h.hl; have := h.hc; nlinarith

theorem rho_pos (h : FanDat k γ l c) : 0 < rho c l γ := div_pos h.hl h.bb_pos

theorem rho_b (h : FanDat k γ l c) : rho c l γ * bb c l γ = l := by
  unfold rho; field_simp [h.bb_pos.ne']

theorem two_rho_cos_lt (h : FanDat k γ l c) : 2 * rho c l γ * Real.cos γ < 1 := by
  have hb := h.bb_pos
  have : 2 * rho c l γ * Real.cos γ * bb c l γ < 1 * bb c l γ := by
    have e : 2 * rho c l γ * Real.cos γ * bb c l γ = 2 * l * Real.cos γ := by
      have := h.rho_b
      linear_combination (2 * Real.cos γ) * this
    rw [e]; unfold bb; have := h.hc; linarith
  exact lt_of_mul_lt_mul_right this hb.le

theorem rho_lt_one (h : FanDat k γ l c) : rho c l γ < 1 := by
  have := h.two_rho_cos_lt; have := h.cos_ge; have := h.rho_pos
  nlinarith

theorem kappa_pos (h : FanDat k γ l c) : 0 < 1 - 2 * rho c l γ * Real.cos γ + rho c l γ ^ 2 := by
  have := h.two_rho_cos_lt; nlinarith [sq_nonneg (rho c l γ)]

/-- `sin (m gamma) > 0` for `0 < m < k`, `>= 0` for `m <= k` -/
theorem sin_m_pos (h : FanDat k γ l c) {m : ℕ} (h1 : 1 ≤ m) (h2 : m < k) : 0 < Real.sin ((m : ℝ) * γ) := by
  have hg := h.gpos
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast h1
  have hm2 : (m : ℝ) + 1 ≤ k := by exact_mod_cast h2
  apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
  nlinarith [h.hγ]

theorem sin_m_nonneg (h : FanDat k γ l c) {m : ℕ} (h2 : m ≤ k) : 0 ≤ Real.sin ((m : ℝ) * γ) := by
  have hg := h.gpos
  have hm2 : (m : ℝ) ≤ k := by exact_mod_cast h2
  apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
  nlinarith [h.hγ]

/-- `F t = rho^t (l sin((t+1) gamma) + c sin(t gamma))` -/
noncomputable def FF (c l γ : ℝ) (t : ℕ) : ℝ := rho c l γ ^ t * (l * Real.sin (((t : ℝ) + 1) * γ) + c * Real.sin ((t : ℝ) * γ))

/-- `G t = rho^t sin((t+1) gamma)` -/
noncomputable def GG (c l γ : ℝ) (t : ℕ) : ℝ := rho c l γ ^ t * Real.sin (((t : ℝ) + 1) * γ)

theorem FF_rec (c l γ : ℝ) (t : ℕ) :
    FF c l γ (t + 2) = 2 * rho c l γ * Real.cos γ * FF c l γ (t + 1) - rho c l γ ^ 2 * FF c l γ t := by
  unfold FF
  have e1 : (((t + 2 : ℕ) : ℝ) + 1) * γ = (((t : ℝ) + 1) * γ) + 2 * γ := by push_cast; ring
  have e2 : (((t + 2 : ℕ) : ℝ)) * γ = ((t : ℝ) * γ) + 2 * γ := by push_cast; ring
  have e3 : (((t + 1 : ℕ) : ℝ) + 1) * γ = (((t : ℝ) + 1) * γ) + γ := by push_cast; ring
  have e4 : (((t + 1 : ℕ) : ℝ)) * γ = ((t : ℝ) * γ) + γ := by push_cast; ring
  rw [e1, e2, e3, e4]
  have s1 := sin_rec (((t : ℝ) + 1) * γ + γ) γ
  have s2 := sin_rec ((t : ℝ) * γ + γ) γ
  have f1 : ((t : ℝ) + 1) * γ + γ - γ = ((t : ℝ) + 1) * γ := by ring
  have f2 : (t : ℝ) * γ + γ - γ = (t : ℝ) * γ := by ring
  have f3 : ((t : ℝ) + 1) * γ + γ + γ = ((t : ℝ) + 1) * γ + 2 * γ := by ring
  have f4 : (t : ℝ) * γ + γ + γ = (t : ℝ) * γ + 2 * γ := by ring
  rw [f1, f3] at s1
  rw [f2, f4] at s2
  rw [pow_succ, pow_succ, pow_succ, s1, s2]
  ring

theorem GG_rec (c l γ : ℝ) (t : ℕ) :
    GG c l γ (t + 2) = 2 * rho c l γ * Real.cos γ * GG c l γ (t + 1) - rho c l γ ^ 2 * GG c l γ t := by
  unfold GG
  have e1 : (((t + 2 : ℕ) : ℝ) + 1) * γ = (((t : ℝ) + 1) * γ) + 2 * γ := by push_cast; ring
  have e3 : (((t + 1 : ℕ) : ℝ) + 1) * γ = (((t : ℝ) + 1) * γ) + γ := by push_cast; ring
  rw [e1, e3]
  have s1 := sin_rec (((t : ℝ) + 1) * γ + γ) γ
  have f1 : ((t : ℝ) + 1) * γ + γ - γ = ((t : ℝ) + 1) * γ := by ring
  have f3 : ((t : ℝ) + 1) * γ + γ + γ = ((t : ℝ) + 1) * γ + 2 * γ := by ring
  rw [f1, f3] at s1
  rw [pow_succ, pow_succ, pow_succ, s1]
  ring

theorem FF_zero (c l γ : ℝ) : FF c l γ 0 = l * Real.sin γ := by
  unfold FF; simp

theorem FF_one (h : FanDat k γ l c) : FF c l γ 1 = l * Real.sin γ := by
  unfold FF
  have : (((1 : ℕ) : ℝ) + 1) * γ = 2 * γ := by norm_num
  rw [this]
  simp only [Nat.cast_one, one_mul, pow_one]
  rw [Real.sin_two_mul]
  have hb := h.rho_b
  unfold bb at hb
  have : rho c l γ * (l * (2 * Real.sin γ * Real.cos γ) + c * Real.sin γ) = (rho c l γ * (c + 2 * l * Real.cos γ)) * Real.sin γ := by ring
  rw [this, hb]

theorem GG_zero (c l γ : ℝ) : GG c l γ 0 = Real.sin γ := by
  unfold GG; simp

theorem GG_one_lt (h : FanDat k γ l c) : GG c l γ 1 < GG c l γ 0 := by
  rw [GG_zero]
  unfold GG
  have : (((1 : ℕ) : ℝ) + 1) * γ = 2 * γ := by norm_num
  rw [this]
  simp only [pow_one]
  rw [Real.sin_two_mul]
  have := h.two_rho_cos_lt
  have := h.sin_g
  nlinarith

theorem FF_pos (h : FanDat k γ l c) {t : ℕ} (ht : t + 1 ≤ k) : 0 < FF c l γ t := by
  unfold FF
  apply mul_pos (pow_pos h.rho_pos t)
  rcases Nat.eq_zero_or_pos t with rfl | hp
  · simp; exact mul_pos h.hl h.sin_g
  · have a1 : 0 ≤ Real.sin (((t : ℝ) + 1) * γ) := by
      have := h.sin_m_nonneg (m := t + 1) ht
      simpa using this
    have a2 : 0 < Real.sin ((t : ℝ) * γ) := h.sin_m_pos hp (by omega)
    have := h.hl; have := h.hc
    nlinarith [mul_nonneg h.hl.le a1, mul_pos h.hc a2]

theorem GG_pos (h : FanDat k γ l c) {t : ℕ} (ht : t + 1 ≤ k) : 0 < GG c l γ t ∨ (t + 1 = k ∧ GG c l γ t = 0) := by
  unfold GG
  have a1 : 0 ≤ Real.sin (((t : ℝ) + 1) * γ) := by
    have := h.sin_m_nonneg (m := t + 1) ht
    simpa using this
  rcases Nat.lt_or_ge (t + 1) k with hl | hge
  · left
    have := h.sin_m_pos (m := t + 1) (by omega) hl
    have h' : Real.sin (((t : ℝ) + 1) * γ) = Real.sin (((t + 1 : ℕ) : ℝ) * γ) := by push_cast; rfl
    exact mul_pos (pow_pos h.rho_pos t) (h' ▸ this)
  · right
    have : t + 1 = k := by omega
    refine ⟨this, ?_⟩
    have : ((t : ℝ) + 1) * γ = Real.pi := by rw [← h.hγ, ← this]; push_cast; ring
    rw [this, Real.sin_pi]; simp

/-- `F t < l sin gamma` for `2 <= t <= k` -/
theorem F_lt (h : FanDat k γ l c) {t : ℕ} (h2 : 2 ≤ t) (hk : t ≤ k) : FF c l γ t < l * Real.sin γ := by
  have hdec := seq_dec (FF c l γ) (2 * rho c l γ * Real.cos γ) (rho c l γ ^ 2) (FF_rec c l γ) h.kappa_pos
    (by positivity) (by rw [FF_one h, FF_zero]) (k - 1) (fun t h1 h2 => FF_pos h (by omega))
  have key : ∀ s, 2 ≤ s → s ≤ k → FF c l γ s < FF c l γ 1 := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base =>
      intro hn
      exact hdec 1 le_rfl (by omega)
    | succ s hs ih =>
      intro hn
      have := ih (by omega)
      have := hdec s (by omega) (by omega)
      linarith
  have := key t h2 hk
  rwa [FF_one h] at this

/-- `G t < sin gamma` for `1 <= t <= k - 1` -/
theorem G_lt (h : FanDat k γ l c) {t : ℕ} (h1 : 1 ≤ t) (hk : t + 1 ≤ k) : GG c l γ t < Real.sin γ := by
  have hdec := seq_dec (GG c l γ) (2 * rho c l γ * Real.cos γ) (rho c l γ ^ 2) (GG_rec c l γ) h.kappa_pos
    (by positivity) (GG_one_lt h).le (k - 2) (fun t h1 h2 => by
      rcases GG_pos h (t := t) (by omega) with h' | ⟨h', _⟩
      · exact h'
      · omega)
  have key : ∀ s, 1 ≤ s → s + 1 ≤ k → GG c l γ s < GG c l γ 0 := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => intro _; exact GG_one_lt h
    | succ s hs ih =>
      intro hn
      have := ih (by omega)
      have := hdec s (by omega) (by omega)
      linarith
  have := key t h1 hk
  rwa [GG_zero] at this

end FanDat

end Erdos634.Draft.Wk61
