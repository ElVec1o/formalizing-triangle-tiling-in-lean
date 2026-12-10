import Mathlib
import Erdos634.Draft.B633NC

/-!
# B633N batch D: the non-square half of Props 26, 28, 30 (Erdos 633, arXiv 2604.03609 v3) for EVERY real dissection, modulo the elliptic-curve facts

SUPERSEDED (2026-10-26, audit gap G8): the named hypotheses `E19`..`E22` are now PROVED (`B633EA`..`B633EG`: `B633EG.e19`..`e22`), unconditional forms `B633EG.prop26_unc`, `prop27_unc`, `prop28_unc`, `prop30_unc`; the text "NOT formalized here" below is out of date, statements kept unchanged.

NOTE, UNAUDITED.  Credit: Michael Beeson, Miklos Laczkovich, Yan X. Zhang (Props 19-22, 26, 28, 30 and their printed proofs); Cohen (Cor. 7.2.2);
LMFDB curves 24.a4, 96.b1, 144.a1, 36.a2 (cited by the paper for the rank-0 facts); Beeson-Rosu, Roșu, Paliy, Herdt.
Formalization debt, not progress on the /goal outcomes.

NAMED HYPOTHESES (number theory, NOT triangle tiling; printed proofs: rank 0 of an elliptic curve, Nagell-Lutz; NOT formalized here, no feasible Mathlib route found):
* `E19`: Prop 19, positive integers `a, b` (over `Int`): `a^2 + b^2 + a b` and `a (a + b)` are not both squares.
* `E20`: Prop 20, `(t^2 - 2)(t^2 - 3)` is not a rational square.
* `E21`: Prop 21, `t != 1, -1/3`: `(2/3)(3 t^2 - 1)/((3 t + 1)(t - 1))` is not a rational square.
* `E22`: Prop 22, `t != 0, 1, -1/3`: `(3 t^2 - 6 t - 1)/((t - 1)(3 t + 1))` is not a rational square.
Sanity (python, brute force, recorded in internal notes): no counter-example with `a, b < 1500`, none for rational `t` of height `< 120` (so the hypotheses are not refuted by search;
they are published theorems of the paper).

Reduction proved here (no hypothesis other than the named `E*`): for any `CongruentDissection N` whose tile is `(alpha, pi/3 - alpha, 2 pi/3)` (vertices 0, 1, 2) and
whose target has the angles of
* Prop 26 `(alpha, alpha + 2 beta, alpha + beta)`: `E19` => `N` not a square (`prop26_ns`);
* Prop 28 `(alpha, 2 alpha, pi - 3 alpha)`: `E21` => `N` not a square (`prop28_ns`);
* Prop 30 `(alpha, 2 beta, 2 alpha + beta)`: `E22` => `N` not a square (`prop30_ns`),
where `sqrt 3 tan(alpha/2)` is rational and `0 < alpha < pi/3`.  The rationality of the ratio of circumdiameters (the printed "scale so that the sides are integers")
is DERIVED from the side decomposition `side_walk_congruent`, as in `prop31_unc`.
-/

open Real Erdos634.Geometry
open Erdos634.Draft.BeesonOther633A Erdos634.Draft.BeesonOther633E Erdos634.Draft.B633NC Erdos634.Geometry.A1Field

namespace Erdos634.Draft.B633ND

variable {N : ℕ}

def E19 : Prop := ∀ a b : ℤ, 0 < a → 0 < b → IsSquare (a ^ 2 + b ^ 2 + a * b) → ¬ IsSquare (a * (a + b))
def E20 : Prop := ∀ t s : ℚ, (t ^ 2 - 2) * (t ^ 2 - 3) ≠ s ^ 2
def E21 : Prop := ∀ t s : ℚ, t ≠ 1 → t ≠ -1 / 3 → (2 / 3) * ((3 * t ^ 2 - 1) / ((3 * t + 1) * (t - 1))) ≠ s ^ 2
def E22 : Prop := ∀ t s : ℚ, t ≠ 0 → t ≠ 1 → t ≠ -1 / 3 → (3 * t ^ 2 - 6 * t - 1) / ((t - 1) * (3 * t + 1)) ≠ s ^ 2

/-! ### the trigonometric kit for `sqrt 3 tan(alpha/2) = 3 t` -/

section kit

variable {α : ℝ} {t : ℚ}

theorem h33 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)

/-- `t` and the standard values. -/
theorem kit (hα : 0 < α) (h1 : α < π / 3) (hr : Cond2 α) :
    ∃ t : ℚ, 0 < t ∧ t < 1 / 3 ∧ sin α = √3 * (2 * t / (1 + 3 * t ^ 2)) ∧ cos α = (1 - 3 * t ^ 2) / (1 + 3 * t ^ 2) := by
  have hpi := pi_pos
  obtain ⟨r, hr⟩ := hr
  have h3p : 0 < √3 := by positivity
  have h3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have htq : ((r / 3 : ℚ) : ℝ) = tan (α / 2) / √3 := by
    push_cast; rw [hr, eq_div_iff h3p.ne']
    linear_combination (tan (α / 2) / 3) * h3
  obtain ⟨tp, tl⟩ := prop10_bounds (β := π / 3 - α) hα (by linarith) (by ring)
  obtain ⟨f1, f2⟩ := prop10_formula3 (t := ((r / 3 : ℚ) : ℝ)) hα (by linarith) htq
  refine ⟨r / 3, ?_, ?_, ?_, ?_⟩
  · have : (0 : ℝ) < ((r / 3 : ℚ) : ℝ) := by rw [htq]; exact tp
    exact_mod_cast this
  · have : ((r / 3 : ℚ) : ℝ) < ((1 / 3 : ℚ) : ℝ) := by rw [htq]; push_cast; exact tl
    exact_mod_cast this
  · rw [f2]; ring
  · exact f1

theorem sin_2pi3 : sin (2 * π / 3) = √3 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]

theorem d_pos (t : ℚ) : (0 : ℝ) < 1 + 3 * (t : ℝ) ^ 2 := by positivity

variable (hs : sin α = √3 * (2 * t / (1 + 3 * t ^ 2))) (hc : cos α = (1 - 3 * t ^ 2) / (1 + 3 * t ^ 2))
include hs hc

theorem sin_beta : sin (π / 3 - α) = √3 * ((1 - 2 * t - 3 * t ^ 2) / (2 * (1 + 3 * t ^ 2))) := by
  have := d_pos t
  rw [sin_sub, sin_pi_div_three, cos_pi_div_three, hs, hc]
  field_simp
  ring

theorem cos_beta : cos (π / 3 - α) = (1 + 6 * t - 3 * t ^ 2) / (2 * (1 + 3 * t ^ 2)) := by
  have := d_pos t
  rw [cos_sub, sin_pi_div_three, cos_pi_div_three, hs, hc]
  field_simp
  linear_combination (2 * (t : ℝ)) * h33

theorem sin_2alpha : sin (2 * α) = √3 * (2 * (2 * t / (1 + 3 * t ^ 2)) * ((1 - 3 * t ^ 2) / (1 + 3 * t ^ 2))) := by
  rw [sin_two_mul, hs, hc]; ring

theorem sin_2beta : sin (2 * (π / 3 - α)) =
    √3 * (2 * ((1 - 2 * t - 3 * t ^ 2) / (2 * (1 + 3 * t ^ 2))) * ((1 + 6 * t - 3 * t ^ 2) / (2 * (1 + 3 * t ^ 2)))) := by
  rw [sin_two_mul, sin_beta hs hc, cos_beta hs hc]; ring

theorem sin_3alpha : sin (π - 3 * α) =
    √3 * (3 * (2 * t / (1 + 3 * t ^ 2)) - 12 * (2 * t / (1 + 3 * t ^ 2)) ^ 3) := by
  rw [sin_pi_sub, sin_three_mul, hs]
  linear_combination (-4 * (2 * (t : ℝ) / (1 + 3 * t ^ 2)) ^ 3 * √3) * h33

theorem sin_2alpha_beta : sin (2 * α + (π / 3 - α)) =
    √3 * (((1 - 3 * t ^ 2) / (1 + 3 * t ^ 2) + 2 * t / (1 + 3 * t ^ 2)) / 2) := by
  rw [show 2 * α + (π / 3 - α) = π / 3 + α by ring, sin_add, sin_pi_div_three, cos_pi_div_three, hs, hc]
  ring

theorem sin_alpha_2beta : sin (α + 2 * (π / 3 - α)) =
    √3 * (2 * t / (1 + 3 * t ^ 2) + (1 - 2 * t - 3 * t ^ 2) / (2 * (1 + 3 * t ^ 2))) := by
  rw [Erdos634.Draft.B633NB.lemma25 (by ring : α + (π / 3 - α) = π / 3), hs, sin_beta hs hc]
  ring

end kit

/-! ### the ratio `rho` and the rational circumdiameter ratio -/

/-- If `Psin(target) = rho * Psin(model)` and `D_T / D_m = m` is rational, then a square `N` forces `rho` to be a rational square. -/
theorem rho_sq (D : CongruentDissection N) (m ρ : ℚ) (hm : circD D.target / circD D.model = m)
    (hρ : Psin D.target = ρ * Psin D.model) (hN : IsSquare N) : ∃ r : ℚ, ρ = r ^ 2 := by
  have h := N_area D
  have hDm := circD_pos D.model
  have hDt := circD_pos D.target
  have hPm := Psin_pos D.model
  have hDt' : circD D.target = m * circD D.model := (div_eq_iff hDm.ne').1 hm
  have hm0 : (m : ℝ) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hDt'; linarith
  rw [hρ, hDt'] at h
  have h2 : (N : ℝ) * (circD D.model ^ 2 * Psin D.model) = (m ^ 2 * ρ) * (circD D.model ^ 2 * Psin D.model) := by
    linear_combination h
  have h3 : (N : ℝ) = m ^ 2 * ρ := mul_right_cancel₀ (by positivity) h2
  obtain ⟨n, hn⟩ := hN
  have h4 : ((n : ℚ) * n : ℚ) = (m : ℚ) ^ 2 * ρ := by
    have : (((n : ℚ) * n : ℚ) : ℝ) = (((m : ℚ) ^ 2 * ρ : ℚ) : ℝ) := by
      push_cast; rw [← h3, hn]; push_cast; ring
    exact_mod_cast this
  have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hm0
  exact ⟨n / m, by field_simp; linarith [h4]⟩

theorem model_ang_sin (D : CongruentDissection N) {α : ℝ}
    (m0 : D.model.angleAt 0 = α) (m1 : D.model.angleAt 1 = π / 3 - α) (m2 : D.model.angleAt 2 = 2 * π / 3) :
    Psin D.model = sin α * sin (π / 3 - α) * (√3 / 2) := by
  unfold Psin; rw [m0, m1, m2, sin_2pi3]

/-- the circumdiameter ratio is rational when `t0 : D.target.angleAt 0 = alpha`. -/
theorem circ_rat0 (D : CongruentDissection N) {α : ℝ} (hα : 0 < α) (h1 : α < π / 3) (hr : Cond2 α)
    (m0 : D.model.angleAt 0 = α) (m1 : D.model.angleAt 1 = π / 3 - α) (m2 : D.model.angleAt 2 = 2 * π / 3)
    (t0 : D.target.angleAt 0 = α) : ∃ m : ℚ, circD D.target / circD D.model = m := by
  have hpi := pi_pos
  have hcomm : Comm α (π / 3 - α) := (prop10_comm_iff (Or.inl (by ring))).2 ((prop10_cond_iff hα (by linarith)).2 hr)
  obtain ⟨⟨qa, hqa⟩, ⟨qb, hqb⟩⟩ := hcomm
  have hg : π - α - (π / 3 - α) = 2 * π / 3 := by ring
  rw [hg] at hqa hqb
  have hs2 : sin (2 * π / 3) ≠ 0 := by rw [sin_2pi3]; positivity
  have hsa : sin α ≠ 0 := (sin_pos_of_pos_of_lt_pi hα (by linarith)).ne'
  have hc : ∀ j, ∃ q : ℚ, (q : ℝ) = sin (D.model.angleAt j) / sin (D.model.angleAt 0) := by
    intro j
    fin_cases j
    · exact ⟨1, by simp [m0, hsa]⟩
    · refine ⟨qb / qa, ?_⟩
      show _ = sin (D.model.angleAt 1) / sin (D.model.angleAt 0)
      rw [m1, m0]; push_cast
      have hqa0 : (qa : ℝ) ≠ 0 := by
        intro h0; rw [h0] at hqa
        exact hsa (by rcases div_eq_zero_iff.1 hqa.symm with h | h; exacts [h, absurd h hs2])
      rw [hqa, hqb, div_div_div_cancel_right₀ hs2]
    · refine ⟨1 / qa, ?_⟩
      show _ = sin (D.model.angleAt 2) / sin (D.model.angleAt 0)
      rw [m2, m0]; push_cast
      have hqa0 : (qa : ℝ) ≠ 0 := by
        intro h0; rw [h0] at hqa
        exact hsa (by rcases div_eq_zero_iff.1 hqa.symm with h | h; exacts [h, absurd h hs2])
      rw [hqa, one_div_div]
  have hsides := model_sides_rat D 0 hc
  obtain ⟨q, hq⟩ := target_side_rat D 0 hsides 0
  exact ⟨q, circ_ratio D 0 0 q hq (by rw [t0, m0])⟩

/-! ### Props 26, 28, 30 -/

theorem key_sq (a0 b0 : ℤ) (u : ℚ) (hb : 0 < b0) (h : ((a0 + b0 : ℤ) : ℚ) / (b0 : ℚ) = u ^ 2) :
    IsSquare (b0 * (b0 + a0)) := by
  have hbQ : (b0 : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [div_eq_iff hbQ] at h
  apply Rat.isSquare_intCast_iff.mp
  exact ⟨u * b0, by push_cast at h ⊢; linear_combination (b0 : ℚ) * h⟩

theorem Bpos {t : ℚ} (h0 : 0 < t) (h1 : t < 1 / 3) : 0 < 1 - 2 * t - 3 * t ^ 2 := by nlinarith

theorem prop26_ns (hE : E19) (D : CongruentDissection N) {α : ℝ} (hα : 0 < α) (h1 : α < π / 3) (hr : Cond2 α)
    (m0 : D.model.angleAt 0 = α) (m1 : D.model.angleAt 1 = π / 3 - α) (m2 : D.model.angleAt 2 = 2 * π / 3)
    (t0 : D.target.angleAt 0 = α) (t1 : D.target.angleAt 1 = α + 2 * (π / 3 - α))
    (t2 : D.target.angleAt 2 = α + (π / 3 - α)) : ¬ IsSquare N := by
  intro hN
  obtain ⟨m, hm⟩ := circ_rat0 D hα h1 hr m0 m1 m2 t0
  obtain ⟨t, ht0, ht1, hs, hc⟩ := kit hα h1 hr
  have hd := d_pos t
  have hB : (0 : ℝ) < 1 - 2 * (t : ℝ) - 3 * (t : ℝ) ^ 2 := by exact_mod_cast Bpos ht0 ht1
  have hρ : Psin D.target = (((2 * t / (1 + 3 * t ^ 2) + (1 - 2 * t - 3 * t ^ 2) / (2 * (1 + 3 * t ^ 2))) /
      ((1 - 2 * t - 3 * t ^ 2) / (2 * (1 + 3 * t ^ 2))) : ℚ) : ℝ) * Psin D.model := by
    have e1 : Psin D.target = sin α * sin (α + 2 * (π / 3 - α)) * sin (α + (π / 3 - α)) := by
      unfold Psin; rw [t0, t1, t2]
    rw [e1, model_ang_sin D m0 m1 m2, sin_alpha_2beta hs hc, hs, sin_beta hs hc,
      show α + (π / 3 - α) = π / 3 by ring, sin_pi_div_three]
    push_cast
    have hB0 := hB.ne'
    have hB1 : (1 - 2 * (t : ℝ) - (t : ℝ) ^ 2 * 3) ≠ 0 := by intro h; apply hB0; linarith
    field_simp
  obtain ⟨u, hu⟩ := rho_sq D m _ hm hρ hN
  -- integers
  have hden : (0 : ℚ) < t.den := by exact_mod_cast t.den_pos
  have ht : t = (t.num : ℚ) / (t.den : ℚ) := (Rat.num_div_den t).symm
  have hp : 0 < t.num := Rat.num_pos.2 ht0
  have hq3 : 3 * t.num < (t.den : ℤ) := by
    have : (3 * t.num : ℚ) < t.den := by
      have h3 := ht1; rw [ht, div_lt_iff₀ hden] at h3; linarith
    exact_mod_cast this
  set p : ℤ := t.num with hpdef
  set q : ℤ := (t.den : ℤ) with hqdef
  have hq0 : 0 < q := by omega
  have hb0 : 0 < q ^ 2 - 2 * p * q - 3 * p ^ 2 := by nlinarith
  have ha0 : 0 < 4 * p * q := by positivity
  have hqQ : (q : ℚ) = t.den := by simp [hqdef]
  have hpQ : (p : ℚ) = t.num := by simp [hpdef]
  have hrel : (((2 * t / (1 + 3 * t ^ 2) + (1 - 2 * t - 3 * t ^ 2) / (2 * (1 + 3 * t ^ 2))) /
      ((1 - 2 * t - 3 * t ^ 2) / (2 * (1 + 3 * t ^ 2))) : ℚ)) =
      ((4 * p * q + (q ^ 2 - 2 * p * q - 3 * p ^ 2) : ℤ) : ℚ) / ((q ^ 2 - 2 * p * q - 3 * p ^ 2 : ℤ) : ℚ) := by
    have hb0Q : ((q ^ 2 - 2 * p * q - 3 * p ^ 2 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hb0.ne'
    have hq0Q : (q : ℚ) ≠ 0 := by exact_mod_cast hq0.ne'
    have htpq : t = (p : ℚ) / q := by rw [hqQ, hpQ]; exact ht
    push_cast at hb0Q ⊢
    rw [htpq]
    field_simp
    ring
  rw [hrel] at hu
  exact hE (q ^ 2 - 2 * p * q - 3 * p ^ 2) (4 * p * q) hb0 ha0 ⟨q ^ 2 + 3 * p ^ 2, by ring⟩
    (key_sq (4 * p * q) _ u hb0 (by simpa [add_comm] using hu))

theorem prop28_ns (hE : E21) (D : CongruentDissection N) {α : ℝ} (hα : 0 < α) (h1 : α < π / 3) (hr : Cond2 α)
    (m0 : D.model.angleAt 0 = α) (m1 : D.model.angleAt 1 = π / 3 - α) (m2 : D.model.angleAt 2 = 2 * π / 3)
    (t0 : D.target.angleAt 0 = α) (t1 : D.target.angleAt 1 = 2 * α) (t2 : D.target.angleAt 2 = π - 3 * α) :
    ¬ IsSquare N := by
  intro hN
  obtain ⟨m, hm⟩ := circ_rat0 D hα h1 hr m0 m1 m2 t0
  obtain ⟨t, ht0, ht1, hs, hc⟩ := kit hα h1 hr
  have hd := d_pos t
  have hB : (0 : ℝ) < 1 - 2 * (t : ℝ) - 3 * (t : ℝ) ^ 2 := by exact_mod_cast Bpos ht0 ht1
  have hρ : Psin D.target = (((4 * (2 * t / (1 + 3 * t ^ 2)) * ((1 - 3 * t ^ 2) / (1 + 3 * t ^ 2)) *
      (3 * (2 * t / (1 + 3 * t ^ 2)) - 12 * (2 * t / (1 + 3 * t ^ 2)) ^ 3)) /
      ((1 - 2 * t - 3 * t ^ 2) / (2 * (1 + 3 * t ^ 2))) : ℚ) : ℝ) * Psin D.model := by
    have e1 : Psin D.target = sin α * sin (2 * α) * sin (π - 3 * α) := by
      unfold Psin; rw [t0, t1, t2]
    rw [e1, model_ang_sin D m0 m1 m2, sin_2alpha hs hc, sin_3alpha hs hc, hs, sin_beta hs hc]
    push_cast
    have hB0 := hB.ne'
    have hB1 : (1 - 2 * (t : ℝ) - (t : ℝ) ^ 2 * 3) ≠ 0 := by intro h; apply hB0; linarith
    field_simp
    try ring
  obtain ⟨u, hu⟩ := rho_sq D m _ hm hρ hN
  have hdQ : (1 + 3 * t ^ 2 : ℚ) ≠ 0 := by positivity
  have hBQ : (1 - 2 * t - 3 * t ^ 2 : ℚ) ≠ 0 := (Bpos ht0 ht1).ne'
  have ht1' : t - 1 ≠ 0 := by intro h; linarith
  have ht3 : 3 * t + 1 ≠ 0 := by intro h; linarith
  have ht0' : t ≠ 0 := ht0.ne'
  have hfne : 12 * t * (t - 1) * (3 * t + 1) / (1 + 3 * t ^ 2) ^ 2 ≠ 0 := by
    apply div_ne_zero _ (pow_ne_zero 2 hdQ)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ht0') ht1') ht3
  apply hE t (u / (12 * t * (t - 1) * (3 * t + 1) / (1 + 3 * t ^ 2) ^ 2)) (by intro h; apply ht1'; linarith)
    (by intro h; apply ht3; linarith)
  rw [div_pow, ← hu]
  field_simp
  try ring

theorem prop30_ns (hE : E22) (D : CongruentDissection N) {α : ℝ} (hα : 0 < α) (h1 : α < π / 3) (hr : Cond2 α)
    (m0 : D.model.angleAt 0 = α) (m1 : D.model.angleAt 1 = π / 3 - α) (m2 : D.model.angleAt 2 = 2 * π / 3)
    (t0 : D.target.angleAt 0 = α) (t1 : D.target.angleAt 1 = 2 * (π / 3 - α))
    (t2 : D.target.angleAt 2 = 2 * α + (π / 3 - α)) : ¬ IsSquare N := by
  intro hN
  obtain ⟨m, hm⟩ := circ_rat0 D hα h1 hr m0 m1 m2 t0
  obtain ⟨t, ht0, ht1, hs, hc⟩ := kit hα h1 hr
  have hd := d_pos t
  have hρ : Psin D.target = ((2 * ((1 + 6 * t - 3 * t ^ 2) / (2 * (1 + 3 * t ^ 2))) *
      ((1 - 3 * t ^ 2) / (1 + 3 * t ^ 2) + 2 * t / (1 + 3 * t ^ 2)) : ℚ) : ℝ) * Psin D.model := by
    have e1 : Psin D.target = sin α * sin (2 * (π / 3 - α)) * sin (2 * α + (π / 3 - α)) := by
      unfold Psin; rw [t0, t1, t2]
    rw [e1, model_ang_sin D m0 m1 m2, sin_2beta hs hc, sin_2alpha_beta hs hc, hs, sin_beta hs hc]
    push_cast
    have hB : (0 : ℝ) < 1 - 2 * (t : ℝ) - 3 * (t : ℝ) ^ 2 := by exact_mod_cast Bpos ht0 ht1
    have hB0 := hB.ne'
    have hB1 : (1 - 2 * (t : ℝ) - (t : ℝ) ^ 2 * 3) ≠ 0 := by intro h; apply hB0; linarith
    field_simp
    try ring
  obtain ⟨u, hu⟩ := rho_sq D m _ hm hρ hN
  have hdQ : (1 + 3 * t ^ 2 : ℚ) ≠ 0 := by positivity
  have ht1' : t - 1 ≠ 0 := by intro h; linarith
  have ht3 : 3 * t + 1 ≠ 0 := by intro h; linarith
  have hfne : (t - 1) * (3 * t + 1) / (1 + 3 * t ^ 2) ≠ 0 := div_ne_zero (mul_ne_zero ht1' ht3) hdQ
  apply hE t (u / ((t - 1) * (3 * t + 1) / (1 + 3 * t ^ 2))) ht0.ne' (by intro h; apply ht1'; linarith)
    (by intro h; apply ht3; linarith)
  rw [div_pow, ← hu]
  field_simp
  try ring

#print axioms prop26_ns
#print axioms prop28_ns
#print axioms prop30_ns

end Erdos634.Draft.B633ND
