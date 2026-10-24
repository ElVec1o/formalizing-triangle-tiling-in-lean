-- Draft/BeesonOther633A.lean -- Beeson, Laczkovich, Zhang, "Solution of Erdos Problem 633"
-- (arXiv 2604.03609v3): Proposition 10 (tan-half form, formulas (3), (4)) and the number-theoretic
-- core of Proposition 31 (the number of tiles of the family `T = (2 alpha, 2 beta, pi/3)`,
-- `sqrt 3 tan(alpha/2) in Q`, is never a square: mod-3 descent).
-- Credit: Beeson, Laczkovich, Zhang (statements and printed proofs); Laczkovich (DM 140 Thm 2.5,
-- existence of the tiling, NOT formalized here and used by the paper only for part (1));
-- Herdt, Rosu, Paliy for the surrounding project; the control is our N = 143 tiling of (39,49,55)
-- by (3,5,7): `t = 1/9`, `N(t) = 143/49`, `143 = N(t) * 7^2`.
-- NOTE / UNAUDITED.  Written 2026-10-24.
-- Printed remark (PRINTED_ISSUES): the proof of Prop 10 sets `t = tan(alpha/2)/sqrt 3`, while the
-- statement (2) reads `sqrt 3 tan(alpha/2) in Q`; these are equivalent (factor 3), so the
-- printed statement is fine, but formula (4) `0 < t < 1/3` refers to the `t` of the proof.
-- Scope: this file proves the trigonometry/arithmetic of Props 10 and 31(2) only. Prop 31 (1)
-- (the tiling exists: Laczkovich Thm 2.5) is not formalized.  Statement of (2) here: if the number
-- of tiles is `N = 4 cos(alpha) cos(beta) * m^2` with `m` rational (the paper's area ratio, with
-- the sides rescaled to integers: that scaling step is the paper's, taken as hypothesis `hN`),
-- then `N` is not a perfect square.
import Mathlib

namespace Erdos634.Draft.BeesonOther633A

open Real

/-! ### mod-3 descent -/

lemma zmod_key1 : ∀ x y k : ZMod 3,
    2 * (y ^ 2 - 3 * x ^ 2) * (y ^ 2 + 6 * x * y - 3 * x ^ 2) = k ^ 2 → y = 0 := by decide

lemma zmod_key2 : ∀ x z m : ZMod 3,
    2 * (3 * z ^ 2 - x ^ 2) * (3 * z ^ 2 + 6 * x * z - x ^ 2) = m ^ 2 → x = 0 := by decide

/-- `P = 2 (b^2 - 3a^2)(b^2 + 6ab - 3a^2)` is never a square for coprime `a, b`. -/
theorem P_not_sq {a b : ℤ} (hab : IsCoprime a b) (k : ℤ) :
    2 * (b ^ 2 - 3 * a ^ 2) * (b ^ 2 + 6 * a * b - 3 * a ^ 2) ≠ k ^ 2 := by
  intro h
  have h3 : (3 : ℤ) ∣ b := by
    have : (((3 : ℕ) : ℤ)) ∣ b := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have := congrArg (Int.cast : ℤ → ZMod 3) h
      push_cast at this
      exact zmod_key1 _ _ _ this
    exact_mod_cast this
  obtain ⟨c, rfl⟩ := h3
  have hk : (3 : ℤ) ∣ k := by
    apply Int.prime_three.dvd_of_dvd_pow (n := 2)
    exact ⟨2 * (3 * c ^ 2 - a ^ 2) * (3 * c ^ 2 + 6 * a * c - a ^ 2) * 3, by rw [← h]; ring⟩
  obtain ⟨m, rfl⟩ := hk
  have hQ : 2 * (3 * c ^ 2 - a ^ 2) * (3 * c ^ 2 + 6 * a * c - a ^ 2) = m ^ 2 := by
    nlinarith [h]
  have h3a : (3 : ℤ) ∣ a := by
    have : (((3 : ℕ) : ℤ)) ∣ a := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have := congrArg (Int.cast : ℤ → ZMod 3) hQ
      push_cast at this
      exact zmod_key2 _ _ _ this
    exact_mod_cast this
  obtain ⟨d, rfl⟩ := h3a
  have h1 : IsCoprime (3 : ℤ) (3 * c) := (IsCoprime.mul_left_iff.mp hab).1
  have h2 : IsCoprime (3 : ℤ) 3 := h1.of_mul_right_left
  have h4 : IsUnit (3 : ℤ) := isCoprime_self.mp h2
  rcases Int.isUnit_iff.mp h4 with h5 | h5 <;> omega

/-- `N(t) = 2 (1 - 3t^2)(1 + 6t - 3t^2)/(1 + 3t^2)^2`. -/
def Nt (t : ℚ) : ℚ := 2 * (1 - 3 * t ^ 2) * (1 + 6 * t - 3 * t ^ 2) / (1 + 3 * t ^ 2) ^ 2

/-- Core of Prop 31 (2): `N(t)` is not the square of a rational, for any rational `t`. -/
theorem Nt_not_sq (t q : ℚ) : Nt t ≠ q ^ 2 := by
  intro h
  have hcop : IsCoprime t.num (t.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd] using t.reduced
  have hb : ((t.den : ℤ) : ℚ) ≠ 0 := by exact_mod_cast t.den_nz
  have ht : t = (t.num : ℚ) / ((t.den : ℤ) : ℚ) := by
    have := (Rat.num_div_den t).symm
    simpa using this
  have hpos : 0 < ((t.den : ℤ) : ℚ) ^ 2 + 3 * (t.num : ℚ) ^ 2 := by
    have : (0 : ℚ) < ((t.den : ℤ) : ℚ) ^ 2 := by positivity
    positivity
  set a := t.num with ha
  set b : ℤ := (t.den : ℤ) with hbdef
  have e : Nt t = (2 * (b ^ 2 - 3 * a ^ 2) * (b ^ 2 + 6 * a * b - 3 * a ^ 2) : ℤ)
      / ((b : ℚ) ^ 2 + 3 * (a : ℚ) ^ 2) ^ 2 := by
    rw [ht]; unfold Nt; push_cast
    have : (1 : ℚ) + 3 * ((a : ℚ) / b) ^ 2 ≠ 0 := by positivity
    field_simp
  rw [e, div_eq_iff (by positivity)] at h
  have hsq : IsSquare (((2 * (b ^ 2 - 3 * a ^ 2) * (b ^ 2 + 6 * a * b - 3 * a ^ 2) : ℤ)) : ℚ) :=
    ⟨q * ((b : ℚ) ^ 2 + 3 * (a : ℚ) ^ 2), by rw [h]; ring⟩
  rw [Rat.isSquare_intCast_iff] at hsq
  obtain ⟨k, hk⟩ := hsq
  exact P_not_sq hcop k (by rw [hk]; ring)

/-! ### Proposition 10 -/

lemma tanhalf_alg (s c : ℝ) (hc : 0 < c) (h : s ^ 2 + c ^ 2 = 1) :
    c ^ 2 - s ^ 2 = (1 - (s / c) ^ 2) / (1 + (s / c) ^ 2) ∧
    2 * s * c = 2 * (s / c) / (1 + (s / c) ^ 2) := by
  have hc' : c ≠ 0 := hc.ne'
  have hd : (1 : ℝ) + (s / c) ^ 2 ≠ 0 := by positivity
  constructor
  · rw [eq_div_iff hd]; field_simp; nlinarith [h]
  · rw [eq_div_iff hd]; field_simp; linear_combination s * h

/-- Formula (3) of Prop 10: with `t = tan(alpha/2)/sqrt 3`. -/
theorem prop10_formula3 {α t : ℝ} (h0 : 0 < α) (hπ : α < π) (ht : t = tan (α / 2) / √3) :
    cos α = (1 - 3 * t ^ 2) / (1 + 3 * t ^ 2) ∧ sin α = 2 * √3 * t / (1 + 3 * t ^ 2) := by
  have hc : 0 < cos (α / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have e1 : cos α = cos (α / 2) ^ 2 - sin (α / 2) ^ 2 := by
    have : α = 2 * (α / 2) := by ring
    conv_lhs => rw [this]
    rw [cos_two_mul]; nlinarith [sin_sq_add_cos_sq (α / 2)]
  have e2 : sin α = 2 * sin (α / 2) * cos (α / 2) := by
    have : α = 2 * (α / 2) := by ring
    conv_lhs => rw [this]
    exact sin_two_mul _
  obtain ⟨k1, k2⟩ := tanhalf_alg (sin (α / 2)) (cos (α / 2)) hc (sin_sq_add_cos_sq (α / 2))
  have hu : tan (α / 2) = sin (α / 2) / cos (α / 2) := tan_eq_sin_div_cos _
  have h3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3p : 0 < √3 := by positivity
  have t3 : 3 * t ^ 2 = tan (α / 2) ^ 2 := by
    rw [ht, div_pow, h3]; ring
  have t1 : √3 * t = tan (α / 2) / 1 * 1 := by
    rw [ht]; field_simp
  constructor
  · rw [e1, k1, t3, hu]
  · rw [e2, k2, t3, hu]
    have : 2 * √3 * t = 2 * (√3 * t) := by ring
    rw [this, t1, hu]; ring

lemma sides_formula {α β : ℝ} (hs : α + β = π / 3 ∨ α + β = 2 * π / 3) :
    ∃ κ : ℝ, (κ = 1 ∨ κ = -1) ∧ sin (π - α - β) = √3 / 2 ∧
      sin β = √3 / 2 * cos α + κ / 2 * sin α := by
  have hg : sin (π - α - β) = √3 / 2 := by
    have : π - α - β = π - (α + β) := by ring
    rw [this, sin_pi_sub]
    rcases hs with h | h
    · rw [h, sin_pi_div_three]
    · have : 2 * π / 3 = π - π / 3 := by ring
      rw [h, this, sin_pi_sub, sin_pi_div_three]
  rcases hs with h | h
  · refine ⟨-1, Or.inr rfl, hg, ?_⟩
    have hb : β = π / 3 - α := by linarith
    rw [hb, sin_sub, sin_pi_div_three, cos_pi_div_three]; ring
  · refine ⟨1, Or.inl rfl, hg, ?_⟩
    have hb : β = (π - π / 3) - α := by linarith
    rw [hb, sin_sub, sin_pi_sub, cos_pi_sub, sin_pi_div_three, cos_pi_div_three]; ring

/-- Commensurable sides of a triangle with angles `(α, β, π-α-β)` (law of sines). -/
def Comm (α β : ℝ) : Prop :=
  (∃ q : ℚ, (q : ℝ) = sin α / sin (π - α - β)) ∧ (∃ q : ℚ, (q : ℝ) = sin β / sin (π - α - β))

/-- Condition (1) of Prop 10. -/
def Cond1 (α : ℝ) : Prop := (∃ p : ℚ, (p : ℝ) = √3 * sin α) ∧ ∃ q : ℚ, (q : ℝ) = cos α

/-- Condition (2) of Prop 10. -/
def Cond2 (α : ℝ) : Prop := ∃ r : ℚ, (r : ℝ) = √3 * tan (α / 2)

/-- **Prop 10, first equivalence**: commensurable iff (1). -/
theorem prop10_comm_iff {α β : ℝ} (hs : α + β = π / 3 ∨ α + β = 2 * π / 3) :
    Comm α β ↔ Cond1 α := by
  obtain ⟨κ, hκ, hg, hb⟩ := sides_formula hs
  have h3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3p : 0 < √3 := by positivity
  have A : sin α / sin (π - α - β) = 2 * (√3 * sin α) / 3 := by
    rw [hg]; field_simp; linear_combination (-sin α) * h3
  have B : sin β / sin (π - α - β) = cos α + κ * (√3 * sin α) / 3 := by
    rw [hg, hb]; field_simp; linear_combination (-(κ * sin α)) * h3
  unfold Comm Cond1
  rw [A, B]
  constructor
  · rintro ⟨⟨q1, h1⟩, ⟨q2, h2⟩⟩
    refine ⟨⟨3 * q1 / 2, ?_⟩, ?_⟩
    · push_cast; rw [h1]; ring
    · rcases hκ with rfl | rfl
      · refine ⟨q2 - q1 / 2, ?_⟩; push_cast
        have : (q1 : ℝ) = 2 * (√3 * sin α) / 3 := h1
        have h2' : (q2 : ℝ) = cos α + 1 * (√3 * sin α) / 3 := h2
        linarith
      · refine ⟨q2 + q1 / 2, ?_⟩; push_cast
        have : (q1 : ℝ) = 2 * (√3 * sin α) / 3 := h1
        have h2' : (q2 : ℝ) = cos α + -1 * (√3 * sin α) / 3 := h2
        linarith
  · rintro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
    refine ⟨⟨2 * p / 3, ?_⟩, ?_⟩
    · push_cast; rw [hp]
    · rcases hκ with rfl | rfl
      · exact ⟨q + p / 3, by push_cast; rw [hp, hq]; ring⟩
      · exact ⟨q - p / 3, by push_cast; rw [hp, hq]; ring⟩

/-- **Prop 10, second equivalence** (1) iff (2). -/
theorem prop10_cond_iff {α : ℝ} (h0 : 0 < α) (hπ : α < π) : Cond1 α ↔ Cond2 α := by
  have h3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3p : 0 < √3 := by positivity
  have hc : 0 < cos (α / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have e1 : 1 + cos α = 2 * cos (α / 2) ^ 2 := by
    have : α = 2 * (α / 2) := by ring
    conv_lhs => rw [this]
    rw [cos_two_mul]; ring
  have e2 : sin α = 2 * sin (α / 2) * cos (α / 2) := by
    have : α = 2 * (α / 2) := by ring
    conv_lhs => rw [this]
    exact sin_two_mul _
  have hpos : 0 < 1 + cos α := by rw [e1]; positivity
  have T : tan (α / 2) = sin α / (1 + cos α) := by
    rw [tan_eq_sin_div_cos, e1, e2]; field_simp
  unfold Cond1 Cond2
  constructor
  · rintro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
    refine ⟨p / (1 + q), ?_⟩
    have hq1 : (1 : ℝ) + q ≠ 0 := by rw [hq]; exact hpos.ne'
    push_cast
    rw [hp, hq, T]; field_simp
  · rintro ⟨r, hr⟩
    obtain ⟨T, hT⟩ : ∃ T : ℚ, (T : ℝ) = tan (α / 2) / √3 := by
      refine ⟨r / 3, ?_⟩
      push_cast; rw [hr, eq_div_iff h3p.ne']
      linear_combination (tan (α / 2) / 3) * h3
    obtain ⟨f1, f2⟩ := prop10_formula3 (t := (T : ℝ)) h0 hπ hT
    refine ⟨⟨6 * T / (1 + 3 * T ^ 2), ?_⟩, ⟨(1 - 3 * T ^ 2) / (1 + 3 * T ^ 2), ?_⟩⟩
    · push_cast
      rw [f2, show √3 * (2 * √3 * (T : ℝ) / (1 + 3 * (T : ℝ) ^ 2))
          = 2 * (√3 * √3) * T / (1 + 3 * T ^ 2) by ring, Real.mul_self_sqrt (by norm_num)]
      ring
    · push_cast; exact f1.symm

/-- **Prop 10 (4)**: if `alpha + beta = pi/3` (tile angle), `0 < t < 1/3`. -/
theorem prop10_bounds {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hs : α + β = π / 3) :
    0 < tan (α / 2) / √3 ∧ tan (α / 2) / √3 < 1 / 3 := by
  have h3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3p : 0 < √3 := by positivity
  have hpi := pi_pos
  constructor
  · apply div_pos _ h3p
    exact tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  · have : tan (α / 2) < tan (π / 6) :=
      tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) (by linarith)
    rw [tan_pi_div_six] at this
    rw [div_lt_iff₀ h3p]
    have e : 1 / √3 = √3 / 3 := by field_simp; nlinarith [h3]
    rw [e] at this
    nlinarith [h3]

/-! ### Proposition 31 (2) -/

/-- `4 cos(alpha) cos(pi/3 - alpha) = N(t)`. -/
theorem N_formula {α t : ℝ} (h0 : 0 < α) (hπ : α < π) (ht : t = tan (α / 2) / √3) :
    4 * cos α * cos (π / 3 - α) = 2 * (1 - 3 * t ^ 2) * (1 + 6 * t - 3 * t ^ 2) / (1 + 3 * t ^ 2) ^ 2 := by
  obtain ⟨f1, f2⟩ := prop10_formula3 h0 hπ ht
  have h3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hd : (1 : ℝ) + 3 * t ^ 2 ≠ 0 := by positivity
  rw [cos_sub, cos_pi_div_three, sin_pi_div_three, f1, f2]
  field_simp
  linear_combination (8 * t * (1 - 3 * t ^ 2)) * h3

/-- **Prop 31 (2)** (arithmetic core).  Let `0 < alpha < pi/3` with `sqrt 3 tan(alpha/2)`
rational and `N = 4 cos(alpha) cos(pi/3 - alpha) * m^2` with `m` rational, `N > 0` a natural
number.  Then `N` is not a perfect square. -/
theorem prop31_not_square {α : ℝ} (h0 : 0 < α) (h1 : α < π / 3) (hr : Cond2 α)
    (N : ℕ) (hN0 : 0 < N) (m : ℚ) (hN : (N : ℝ) = 4 * cos α * cos (π / 3 - α) * (m : ℝ) ^ 2) :
    ¬ IsSquare N := by
  obtain ⟨r, hr⟩ := hr
  have hpi := pi_pos
  have h3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3p : 0 < √3 := by positivity
  have htq : ((r / 3 : ℚ) : ℝ) = tan (α / 2) / √3 := by
    push_cast; rw [hr, eq_div_iff h3p.ne']
    linear_combination (tan (α / 2) / 3) * h3
  have hF := N_formula (t := ((r / 3 : ℚ) : ℝ)) h0 (by linarith) htq
  have hNt : (N : ℝ) = ((Nt (r / 3) * m ^ 2 : ℚ) : ℝ) := by
    rw [hN, hF]; unfold Nt; push_cast; ring
  have hNq : (N : ℚ) = Nt (r / 3) * m ^ 2 := by exact_mod_cast hNt
  rintro ⟨n, hn⟩
  have hm : m ≠ 0 := by
    rintro rfl
    simp at hNq
    omega
  apply Nt_not_sq (r / 3) ((n : ℚ) / m)
  have : (N : ℚ) = (n : ℚ) ^ 2 := by rw [hn]; push_cast; ring
  rw [div_pow]
  field_simp
  rw [← this]; exact hNq.symm.trans (by ring) |>.symm ▸ by linarith [hNq]

/-! ### Control: the N = 143 tiling of (39,49,55) by the tile (3,5,7) -/

/-- `cos alpha = 13/14` (the angle opposite 3 in the tile (3,5,7)) gives `t = 1/9`. -/
theorem control143_t {α : ℝ} (h0 : 0 < α) (h1 : α < π / 3) (hc : cos α = 13 / 14) :
    tan (α / 2) / √3 = 1 / 9 := by
  have hpi := pi_pos
  obtain ⟨f1, -⟩ := prop10_formula3 (t := tan (α / 2) / √3) h0 (by linarith) rfl
  obtain ⟨tp, -⟩ := prop10_bounds (β := π / 3 - α) h0 (by linarith) (by ring)
  set t := tan (α / 2) / √3
  rw [hc] at f1
  have hd : (1 : ℝ) + 3 * t ^ 2 ≠ 0 := by positivity
  rw [eq_div_iff hd] at f1
  nlinarith [tp]

theorem Nt_one_ninth : Nt (1 / 9) = 143 / 49 := by unfold Nt; norm_num

theorem count143 : (143 : ℚ) = Nt (1 / 9) * 7 ^ 2 := by rw [Nt_one_ninth]; norm_num

theorem not_square_143 : ¬ IsSquare (143 : ℕ) := by
  rintro ⟨r, hr⟩
  have : r < 13 := by nlinarith
  interval_cases r <;> omega

/-- The hypotheses of Prop 31 are satisfied by the 143 tiling: there is `alpha` in `(0, pi/3)`
with `cos alpha = 13/14`, `Cond2 alpha`, and `143 = 4 cos alpha cos(pi/3 - alpha) * 7^2 / 49 ...`
(i.e. `m = 7/7 = 1` after the paper's scaling is replaced by `m^2 = 49/49`: we take `m = 1` and
`N = 143/49 * 49`, so `4 cos cos = 143/49` and `N = 143 = (143/49) * 7^2` with `m = 7`). -/
theorem control143 :
    ∃ α : ℝ, 0 < α ∧ α < π / 3 ∧ cos α = 13 / 14 ∧ Cond2 α ∧
      (143 : ℝ) = 4 * cos α * cos (π / 3 - α) * ((7 : ℚ) : ℝ) ^ 2 := by
  have hpi := pi_pos
  have h3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hα0 : 0 < arccos (13 / 14) := arccos_pos.mpr (by norm_num)
  have hc : cos (arccos (13 / 14 : ℝ)) = 13 / 14 := cos_arccos (by norm_num) (by norm_num)
  have hα1 : arccos (13 / 14 : ℝ) < π / 3 := by
    by_contra hh
    push_neg at hh
    have := cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [arccos_le_pi (13 / 14 : ℝ)]) hh
    rw [hc, cos_pi_div_three] at this
    norm_num at this
  have ht := control143_t hα0 hα1 hc
  have hF := N_formula (t := 1 / 9) hα0 (by linarith) ht.symm
  refine ⟨arccos (13 / 14), hα0, hα1, hc, ⟨3 * (1 / 9), ?_⟩, ?_⟩
  · have h3p : 0 < √3 := by positivity
    push_cast
    have : tan (arccos (13 / 14) / 2) = √3 * (1 / 9) := by
      rw [div_eq_iff h3p.ne'] at ht; linarith
    rw [this]; nlinarith [h3]
  · rw [hF]; push_cast; norm_num

end Erdos634.Draft.BeesonOther633A

#print axioms Erdos634.Draft.BeesonOther633A.P_not_sq
#print axioms Erdos634.Draft.BeesonOther633A.Nt_not_sq
#print axioms Erdos634.Draft.BeesonOther633A.prop10_formula3
#print axioms Erdos634.Draft.BeesonOther633A.prop10_comm_iff
#print axioms Erdos634.Draft.BeesonOther633A.prop10_cond_iff
#print axioms Erdos634.Draft.BeesonOther633A.prop10_bounds
#print axioms Erdos634.Draft.BeesonOther633A.prop31_not_square
#print axioms Erdos634.Draft.BeesonOther633A.control143
#print axioms Erdos634.Draft.BeesonOther633A.count143
