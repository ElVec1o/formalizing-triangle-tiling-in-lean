import Erdos634.Draft.Wk62P

/-!
# Wk63B: DCG 19 Theorem 3, Case II (`k gamma = 2 pi`, `k = 2h+1` odd): data of the spiral fan `D` and its trigonometric sign windows (atom T3-2c, part 1)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3, Case II.
`DD h gamma l c`: `k = 2h+1`, `2 <= h`, `k gamma = 2 pi`, `0 < l <= c` (`T_1`: short base `c`, legs `l`, long base `b = c + 2 l cos gamma > l`, ratio `rho = l/b < 1`).
(Even `k` reduces to Case I: `Wk63A.caseII_even`.  The condition `l <= c` is ours; it gives `rho < 1`, i.e. the last leg of the spiral ends inside the first long base.)
* `sin_pos_t` (`1 <= t <= h`), `sin_neg_t` (`h+1 <= t <= 2h`): `sin (t gamma)` has the sign of the position of `t gamma` in `(0, pi)`, `(pi, 2 pi)`;
* `SV t = c sin (t gamma) + l sin ((t+1) gamma)`: `SV_pos` (`t <= h-1`), `SV_neg` (`h+1 <= t <= 2h`) and `SV_per` (period `k`);
* `FF_lt_D`: `FF t < l sin gamma` for `2 <= t <= 2h` (the heights of the vertices `S_j` above the side).
-/

namespace Erdos634.Draft.Wk63

open Real Erdos634.Draft.Wk61 FanDat

structure DD (h : ℕ) (γ l c : ℝ) : Prop where
  hh : 2 ≤ h
  hγ : ((2 * h + 1 : ℕ) : ℝ) * γ = 2 * Real.pi
  hl : 0 < l
  hcl : l ≤ c

namespace DD
variable {h : ℕ} {γ l c : ℝ}

theorem gpos (H : DD h γ l c) : 0 < γ := by
  have := H.hγ
  by_contra hn; push_neg at hn
  have h1 : ((2 * h + 1 : ℕ) : ℝ) * γ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hn
  linarith [Real.pi_pos]

theorem hγ' (H : DD h γ l c) : ((2 : ℝ) * h + 1) * γ = 2 * Real.pi := by
  have := H.hγ; push_cast at this; exact this

theorem g_lt (H : DD h γ l c) : γ < Real.pi / 2 := by
  have h2 : (2 : ℝ) ≤ h := by exact_mod_cast H.hh
  have := H.hγ'; have := H.gpos
  nlinarith [Real.pi_pos]

theorem cos_pos' (H : DD h γ l c) : 0 < Real.cos γ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [H.g_lt, Real.pi_pos, H.gpos], H.g_lt⟩

theorem sin_g (H : DD h γ l c) : 0 < Real.sin γ :=
  Real.sin_pos_of_pos_of_lt_pi H.gpos (by linarith [H.g_lt, Real.pi_pos])

theorem hγh (H : DD h γ l c) : (h : ℝ) * γ = Real.pi - γ / 2 := by
  have := H.hγ'; linarith

theorem sin_pos_t (H : DD h γ l c) {t : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ h) : 0 < Real.sin ((t : ℝ) * γ) := by
  have := H.gpos
  have ht : (t : ℝ) ≤ h := by exact_mod_cast h2
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast h1
  apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
  nlinarith [H.hγh]

theorem sin_neg_t (H : DD h γ l c) {t : ℕ} (h1 : h + 1 ≤ t) (h2 : t ≤ 2 * h) : Real.sin ((t : ℝ) * γ) < 0 := by
  have hg := H.gpos
  have e : (t : ℝ) * γ = 2 * Real.pi - (((2 * h + 1 - t : ℕ) : ℝ) * γ) := by
    have : ((2 * h + 1 - t : ℕ) : ℝ) = (2 * h + 1 : ℝ) - t := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [this]; linarith [H.hγ']
  rw [e, Real.sin_two_pi_sub]
  have := H.sin_pos_t (t := 2 * h + 1 - t) (by omega) (by omega)
  linarith

theorem sin_k (H : DD h γ l c) : Real.sin (((2 * h + 1 : ℕ) : ℝ) * γ) = 0 := by rw [H.hγ]; exact Real.sin_two_pi

theorem sin_zero_t : Real.sin (((0 : ℕ) : ℝ) * γ) = 0 := by simp

/-- the sign function `SV t = c sin (t gamma) + l sin ((t+1) gamma)` -/
noncomputable def SV (c l γ : ℝ) (t : ℕ) : ℝ := c * Real.sin ((t : ℝ) * γ) + l * Real.sin (((t : ℝ) + 1) * γ)

theorem SV_pos (H : DD h γ l c) {t : ℕ} (ht : t + 1 ≤ h) : 0 < SV c l γ t := by
  unfold SV
  have hc : 0 < c := lt_of_lt_of_le H.hl H.hcl
  have a : 0 ≤ Real.sin ((t : ℝ) * γ) := by
    rcases Nat.eq_zero_or_pos t with rfl | h0
    · simp
    · exact (H.sin_pos_t h0 (by omega)).le
  have b : 0 < Real.sin (((t : ℝ) + 1) * γ) := by
    have := H.sin_pos_t (t := t + 1) (by omega) ht
    simpa using this
  have := H.hl
  positivity

theorem SV_neg (H : DD h γ l c) {t : ℕ} (h1 : h + 1 ≤ t) (h2 : t ≤ 2 * h) : SV c l γ t < 0 := by
  unfold SV
  have hc : 0 < c := lt_of_lt_of_le H.hl H.hcl
  have a : Real.sin ((t : ℝ) * γ) < 0 := H.sin_neg_t h1 h2
  have b : Real.sin (((t : ℝ) + 1) * γ) ≤ 0 := by
    rcases (by omega : t + 1 ≤ 2 * h ∨ t = 2 * h) with hh | hh
    · have := H.sin_neg_t (t := t + 1) (by omega) hh
      have e : (((t + 1 : ℕ) : ℝ)) * γ = ((t : ℝ) + 1) * γ := by push_cast; ring
      rw [e] at this; exact this.le
    · subst hh
      have e : ((((2 * h : ℕ) : ℝ)) + 1) * γ = ((2 * h + 1 : ℕ) : ℝ) * γ := by push_cast; ring
      rw [e, H.sin_k]
  have := H.hl
  nlinarith

theorem SV_per (H : DD h γ l c) (t : ℕ) : SV c l γ (t + (2 * h + 1)) = SV c l γ t := by
  unfold SV
  have e1 : ((t + (2 * h + 1) : ℕ) : ℝ) * γ = (t : ℝ) * γ + 2 * Real.pi := by push_cast; linarith [H.hγ']
  have e2 : (((t + (2 * h + 1) : ℕ) : ℝ) + 1) * γ = ((t : ℝ) + 1) * γ + 2 * Real.pi := by push_cast; linarith [H.hγ']
  rw [e1, e2, Real.sin_add_two_pi, Real.sin_add_two_pi]

theorem bb_pos (H : DD h γ l c) : 0 < bb c l γ := by
  unfold bb
  have := H.cos_pos'; have := H.hl; have := H.hcl
  nlinarith

theorem l_lt_b (H : DD h γ l c) : l < bb c l γ := by
  unfold bb
  have := H.cos_pos'; have := H.hl; have := H.hcl
  nlinarith

theorem rho_pos (H : DD h γ l c) : 0 < rho c l γ := div_pos H.hl H.bb_pos

theorem rho_b (H : DD h γ l c) : rho c l γ * bb c l γ = l := by
  unfold rho; field_simp [H.bb_pos.ne']

theorem rho_lt_one (H : DD h γ l c) : rho c l γ < 1 := by
  unfold rho
  rw [div_lt_one H.bb_pos]; exact H.l_lt_b

theorem kappa_pos (H : DD h γ l c) : 0 < 1 - 2 * rho c l γ * Real.cos γ + rho c l γ ^ 2 := by
  have h1 := H.rho_pos; have h2 := H.rho_lt_one; have h3 := H.cos_pos'
  have h4 : Real.cos γ < 1 := by
    nlinarith [Real.sin_sq_add_cos_sq γ, H.sin_g, H.cos_pos']
  nlinarith [sq_nonneg (1 - rho c l γ)]

theorem FF_eq_rho_SV (c l γ : ℝ) (t : ℕ) : FF c l γ t = rho c l γ ^ t * SV c l γ t := by
  unfold FF SV; ring

/-- the heights of the vertices `S_{t+1}` above the side: `FF t < l sin gamma` for `2 <= t <= 2h` -/
theorem FF_lt_D (H : DD h γ l c) {t : ℕ} (h1 : 2 ≤ t) (h2 : t ≤ 2 * h) : FF c l γ t < l * Real.sin γ := by
  have hr := H.rho_pos
  have hs := H.sin_g
  have hl := H.hl
  have F0 : FF c l γ 0 = l * Real.sin γ := FF_zero c l γ
  have F1 : FF c l γ 1 = l * Real.sin γ := by
    unfold FF
    have : (((1 : ℕ) : ℝ) + 1) * γ = 2 * γ := by norm_num
    rw [this]
    simp only [Nat.cast_one, one_mul, pow_one]
    rw [Real.sin_two_mul]
    have hb := H.rho_b
    unfold bb at hb
    have : rho c l γ * (l * (2 * Real.sin γ * Real.cos γ) + c * Real.sin γ) = (rho c l γ * (c + 2 * l * Real.cos γ)) * Real.sin γ := by ring
    rw [this, hb]
  by_cases hth : t ≤ h
  · have hdec := seq_dec (fun t => FF c l γ t) (2 * rho c l γ * Real.cos γ) (rho c l γ ^ 2)
      (fun t => FF_rec c l γ t) H.kappa_pos (by positivity) (by show FF c l γ 1 ≤ FF c l γ 0; rw [F1, F0]) (h - 1)
      (fun s hs1 hs2 => by
        show 0 < FF c l γ s
        rw [FF_eq_rho_SV]
        exact mul_pos (pow_pos hr s) (H.SV_pos (by omega)))
    have key : ∀ s, 1 ≤ s → s ≤ h → FF c l γ s ≤ l * Real.sin γ := by
      intro s hs1 hs2
      induction s, hs1 using Nat.le_induction with
      | base => rw [F1]
      | succ s hs ih =>
        have := hdec s hs (by omega)
        have := ih (by omega)
        simp only at *
        linarith
    -- strictness from the first step
    have strict : ∀ s, 2 ≤ s → s ≤ h → FF c l γ s < l * Real.sin γ := by
      intro s hs1 hs2
      induction s, hs1 using Nat.le_induction with
      | base =>
        have := hdec 1 le_rfl (by omega)
        simp only at this
        rw [F1] at this; exact this
      | succ s hs ih =>
        have := hdec s (by omega) (by omega)
        have := ih (by omega)
        simp only at *
        linarith
    exact strict t h1 hth
  · push_neg at hth
    rw [FF_eq_rho_SV]
    have := H.SV_neg (t := t) (by omega) h2
    have := pow_pos hr t
    nlinarith

end DD

end Erdos634.Draft.Wk63
