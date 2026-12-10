import Erdos634.Draft.Wk89A
import Erdos634.Draft.LaczFormalThm21vFix

/-!
# Wk107A: Theorem 2.1 of DCG 48 (2012) with the angle labels fixed as printed is false as stated (case (v)); the corrected form holds

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, Theorem 2.1, including the existence argument for case (v)).
The corrected form, "(i)-(ix) possibly after interchanging `α` and `β`", is `RG.theorem21_unconditional_printed_v`.

The statement negated here, `Thm21PrintedFixedLabels`, quantifies over every tiling and every labelling `(α, β, γ)` of the model
(vertex order `0, 1, 2`) that meets the printed hypothesis, with conclusion `RG.Thm21ConclP`: cases (i)-(ix), case (v) with
`q = sin α / sin β`.  In the paper itself the proof of Lemma 6.3 interchanges `α` and `β` ("the roles of α and β are symmetric");
the statement of Theorem 2.1 does not contain that clause.

Instance: the equiangular octagon with sides `1, 1/2, 1/4, 3/10` repeated, `tan α₀ = 1/(2√2 - 1)`, `β₀ = 3π/4 - α₀`, `γ = π/4`.
`(α₀, β₀, γ)` satisfies printed (v) (`q = 1/2`), so a regular tiling exists.  For the labelling `(β₀, α₀, γ)`, which also meets the
hypothesis, none of (i)-(ix) holds.
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.CertCoord Erdos634.TilePlacement
open Erdos634.Draft.LaczFormal.RG (relabel sw01 relabel_sw_angle0 relabel_sw_angle1 relabel_angleAt Concl5P Thm21ConclP regularPQ_sw01)
open Erdos634.Draft.LaczFormal.IsoWit (hh hh_pos hh_sq)
open Erdos634.Draft.Wk59 (dist_of_sq angle_135)
open Erdos634.Draft.Wk89 (hh_lt_one al be al_pos al_lt be_pos sin_al_rel sin_al_two sin_be_pos q_eq alpha_ne_beta)

namespace Erdos634.Draft.Wk107

/-! ## the octagon -/

noncomputable def px : Fin 8 → ℝ := ![0, 1, 1 + hh / 2, 1 + hh / 2, 1 + hh / 5, hh / 5, -(3 * hh / 10), -(3 * hh / 10)]
noncomputable def py : Fin 8 → ℝ :=
  ![0, 0, hh / 2, hh / 2 + 1 / 4, 4 * hh / 5 + 1 / 4, 4 * hh / 5 + 1 / 4, 3 * hh / 10 + 1 / 4, 3 * hh / 10]
/-- The side lengths `1, 1/2, 1/4, 3/10, 1, 1/2, 1/4, 3/10`. -/
noncomputable def sl : Fin 8 → ℝ := ![1, 1 / 2, 1 / 4, 3 / 10, 1, 1 / 2, 1 / 4, 3 / 10]

noncomputable def oct4 : ConvPoly 8 where
  v := fun k => mkPt (px k) (py k)
  three_le := by norm_num
  left := by
    intro i j hji hji1
    have := hh_pos; have := hh_sq; have := hh_lt_one
    fin_cases i <;> fin_cases j <;> first | (exfalso; revert hji hji1; decide) | (simp [cross2, mkPt, px, py] <;> nlinarith)

theorem oct4_side (i : Fin 8) : oct4.side i = sl i := by
  have := hh_pos; have := hh_sq
  unfold ConvPoly.side
  apply dist_of_sq
  · fin_cases i <;> simp [sl] <;> norm_num
  · fin_cases i <;> simp [oct4, mkPt, px, py, sl] <;> nlinarith

theorem oct4_angle (i : Fin 8) : oct4.angle i = 3 * Real.pi / 4 := by
  have := hh_pos; have := hh_sq
  have h1 := oct4_side (i - 1)
  have h2 := oct4_side i
  have hs1 : 0 < sl (i - 1) := by fin_cases i <;> simp [sl]
  have hs2 : 0 < sl i := by fin_cases i <;> simp [sl]
  have hA : ‖oct4.v (i - 1) - oct4.v i‖ = sl (i - 1) := by
    rw [← dist_eq_norm, ← h1]; unfold ConvPoly.side; rw [sub_add_cancel]
  have hC : ‖oct4.v (i + 1) - oct4.v i‖ = sl i := by
    rw [← dist_eq_norm, dist_comm, ← h2]; rfl
  unfold ConvPoly.angle
  refine angle_135 _ _ _ _ _ hs1 hs2 hA hC ?_
  fin_cases i <;> simp [oct4, mkPt, px, py, sl] <;> nlinarith

theorem oct4_symm (i : Fin 8) : oct4.side i = oct4.side (i + Fin.ofNat 8 4) := by
  rw [oct4_side, oct4_side]; fin_cases i <;> rfl

theorem sl_bounds (i : Fin 8) : 1 / 4 ≤ sl i ∧ sl i ≤ 1 := by
  fin_cases i <;> simp [sl] <;> norm_num

theorem oct4_rat : RationalPoly oct4 := by
  intro i j
  rw [oct4_side, oct4_side]
  have h : ∀ i : Fin 8, ∃ n : ℕ, 0 < n ∧ sl i = (n : ℝ) / 20 := by
    intro i
    fin_cases i
    · exact ⟨20, by norm_num, by simp [sl]⟩
    · exact ⟨10, by norm_num, by simp [sl]; norm_num⟩
    · exact ⟨5, by norm_num, by simp [sl]; norm_num⟩
    · exact ⟨6, by norm_num, by simp [sl]; norm_num⟩
    · exact ⟨20, by norm_num, by simp [sl]⟩
    · exact ⟨10, by norm_num, by simp [sl]; norm_num⟩
    · exact ⟨5, by norm_num, by simp [sl]; norm_num⟩
    · exact ⟨6, by norm_num, by simp [sl]; norm_num⟩
  obtain ⟨m, hm, em⟩ := h i
  obtain ⟨n, hn, en⟩ := h j
  exact ⟨n, m, hn, hm, by rw [em, en]; ring⟩

theorem oct4_data : (∀ n : ℕ, n + 2 < 4 → oct4.side (0 + Fin.ofNat 8 (n + 1)) = (1 / 2) * oct4.side (0 + Fin.ofNat 8 n)) ∧
    (1 / 2 : ℝ) ^ (4 - 1) * oct4.side (0 + Fin.ofNat 8 0) ≤ oct4.side (0 + Fin.ofNat 8 (4 - 1)) := by
  constructor
  · intro n hn
    have hn' : n < 2 := by omega
    interval_cases n <;> simp [oct4_side, sl, Fin.ofNat] <;> norm_num
  · simp [oct4_side, sl, Fin.ofNat] <;> norm_num

/-! ## the angles and the sines -/

theorem sin_al_pos : 0 < Real.sin al :=
  Real.sin_pos_of_pos_of_lt_pi al_pos (by linarith [al_lt, Real.pi_pos])

theorem al_ne_quarter : al ≠ Real.pi / 4 := by
  intro h
  have h1 := sin_al_two
  have h2 := Real.sin_le_one be
  rw [h, Real.sin_pi_div_four] at h1
  have h3 : Real.sqrt 2 ≤ 1 := by linarith
  have h4 : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

theorem be_ne_quarter : be ≠ Real.pi / 4 := by
  unfold Erdos634.Draft.Wk89.be
  intro h
  linarith [al_lt]

theorem three_quarter_ne_quarter : (3 * Real.pi / 4 : ℝ) ≠ Real.pi / 4 := by
  intro h; linarith [Real.pi_pos]

/-- The quotient for the interchanged labels is `2`. -/
theorem q_swapped : Real.sin be / Real.sin al = 2 := by
  rw [div_eq_iff sin_al_pos.ne', ← sin_al_two]

/-- `(sin γ / sin α₀)^2 = 5 - 2√2`, written for any `p, q` with `p sin α₀ = q sin (π/4)`. -/
theorem sine_square (p q : ℝ) (h : p * Real.sin al = q * Real.sin (Real.pi / 4)) :
    p ^ 2 = q ^ 2 * (5 - 2 * Real.sqrt 2) := by
  have hs : Real.sin (Real.pi / 4) = hh := by
    rw [Real.sin_pi_div_four]; unfold hh; ring
  have h4 : hh * 4 = 2 * Real.sqrt 2 := by unfold hh; ring
  rw [hs] at h
  have hrel := sin_al_rel
  have hc := Real.sin_sq_add_cos_sq al
  have h2 := hh_sq
  have h2' : hh ^ 2 = 1 / 2 := by nlinarith
  -- `sin² α₀ · ((2 - h)² + h²) = h²`
  have key : Real.sin al ^ 2 * ((2 - hh) ^ 2 + hh ^ 2) = hh ^ 2 := by
    have e : (Real.sin al * (2 - hh)) ^ 2 = (hh * Real.cos al) ^ 2 := by rw [hrel]
    linear_combination e + hh ^ 2 * hc
  have e2 : (p * Real.sin al) ^ 2 = (q * hh) ^ 2 := by rw [h]
  have e3 : p ^ 2 * hh ^ 2 = q ^ 2 * hh ^ 2 * ((2 - hh) ^ 2 + hh ^ 2) := by
    linear_combination ((2 - hh) ^ 2 + hh ^ 2) * e2 - p ^ 2 * key
  have e4 : (2 - hh) ^ 2 + hh ^ 2 = 5 - 2 * Real.sqrt 2 := by
    linear_combination 2 * h2' - h4
  have e5 : p ^ 2 * hh ^ 2 = q ^ 2 * (5 - 2 * Real.sqrt 2) * hh ^ 2 := by
    rw [e3, e4]; ring
  exact mul_right_cancel₀ (pow_ne_zero 2 hh_pos.ne') e5

/-- `sin α₀` and `sin (π/4)` are not commensurable, since `5 - 2√2` is irrational. -/
theorem not_comm_sin : ¬ Comm (Real.sin al) (Real.sin (Real.pi / 4)) := by
  rintro ⟨p, q, hp, hq, h⟩
  have h1 := sine_square p q h
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  apply irrational_sqrt_two
  refine ⟨(5 - ((p : ℚ) / q) ^ 2) / 2, ?_⟩
  have h2 : ((p : ℝ) / q) ^ 2 = 5 - 2 * Real.sqrt 2 := by
    rw [div_pow, h1, mul_div_cancel_left₀ _ (pow_ne_zero 2 hq')]
  push_cast
  rw [h2]; ring

/-! ## none of (i)-(ix) for the interchanged labels -/

section Fail
variable {N : ℕ} (C : CongruentRegionDissection N)
  (h0 : angleAt C.model 0 = be) (h1 : angleAt C.model 1 = al) (h2 : angleAt C.model 2 = Real.pi / 4)

include h2 in
theorem not_c1 : ¬ Concl1 C oct4 := by
  rintro ⟨⟨hM, -⟩, -⟩; exact absurd hM (by norm_num)

include h2 in
theorem not_c2 : ¬ Concl2 C oct4 := by
  rintro ⟨-, ⟨i, j, -, hk, -⟩, -⟩
  have : ∀ i j : Fin 8, ∃ k, k ≠ i ∧ k ≠ j := by decide
  obtain ⟨k, hki, hkj⟩ := this i j
  have h := hk k hki hkj
  rw [oct4_angle, h2] at h
  exact three_quarter_ne_quarter h

include h1 h2 in
/-- (iii): the angle pattern holds here; the case fails because `sin α₀`, `sin γ` are not commensurable. -/
theorem not_c3 : ¬ Concl3 C oct4 := by
  rintro ⟨-, -, -, hs, -⟩
  rw [h1, h2] at hs
  exact not_comm_sin hs

theorem not_c4 : ¬ Concl4 C oct4 := by
  rintro ⟨hM, -⟩; exact absurd hM (by norm_num)

include h0 h1 in
/-- (v) with `q = sin β₀ / sin α₀ = 2`: excluded for every start `s` and both directions `rev`.  The argument is uniform: every side
lies in `[1/4, 1]`, so `a_4 ≥ 2^3 a_1 ≥ 2` is impossible. -/
theorem not_c5 : ¬ Concl5P C oct4 := by
  rintro ⟨k, hM, -, -, -, -, q, hq, s, rev, a, ha, -, hbd⟩
  have hk : k = 4 := by omega
  subst hk
  rw [h0, h1, q_swapped] at hq
  subst hq
  have hb : ∀ n, 1 / 4 ≤ a n ∧ a n ≤ 1 := by
    intro n
    rw [ha n]
    cases rev
    · simp only [Bool.false_eq_true, if_false, oct4_side]; exact sl_bounds _
    · simp only [if_true, oct4_side]; exact sl_bounds _
  have e : (2 : ℝ) ^ (4 - 1) = 8 := by norm_num
  rw [e] at hbd
  have := (hb 0).1
  have := (hb (4 - 1)).2
  linarith

theorem not_c6 : ¬ Concl6 C oct4 := by
  rintro ⟨hM, -⟩; exact absurd hM (by norm_num)

theorem not_c7 : ¬ Concl7 C oct4 := by
  rintro ⟨hs, -⟩
  have h := hs 1
  rw [oct4_side, oct4_side] at h
  simp [sl] at h

theorem not_c8 : ¬ Concl8 C oct4 := by
  rintro ⟨-, hM, -⟩; exact absurd hM (by norm_num)

theorem not_c9 : ¬ Concl9 C oct4 := by
  rintro ⟨hM, -⟩; exact absurd hM (by norm_num)

include h0 h1 h2 in
theorem not_conclP : ¬ Thm21ConclP C oct4 := by
  rintro (h | h | h | h | h | h | h | h | h)
  · exact not_c1 C h2 h
  · exact not_c2 C h2 h
  · exact not_c3 C h1 h2 h
  · exact not_c4 C h
  · exact not_c5 C h0 h1 h
  · exact not_c6 C h
  · exact not_c7 C h
  · exact not_c8 C h
  · exact not_c9 C h

end Fail

/-! ## the printed hypothesis, counted by value -/

/-- With pairwise different model angles `α, β` (from each other and from the third angle), `RegularPQ` is the printed hypothesis
counted by the VALUE of the angle: at every point the number of tile corners with angle `α` equals the number with angle `β`. -/
theorem regular_by_value {N : ℕ} (C : CongruentRegionDissection N) (hreg : RegularPQ C)
    (h01 : angleAt C.model 0 ≠ angleAt C.model 1) (h02 : angleAt C.model 0 ≠ angleAt C.model 2)
    (h12 : angleAt C.model 1 ≠ angleAt C.model 2) (X : Plane) :
    (open Classical in (Finset.univ.filter (fun p : Fin N × Fin 3 =>
        (C.tile p.1).pts p.2 = X ∧ angleAt (C.tile p.1) p.2 = angleAt C.model 0)).card) =
    (open Classical in (Finset.univ.filter (fun p : Fin N × Fin 3 =>
        (C.tile p.1).pts p.2 = X ∧ angleAt (C.tile p.1) p.2 = angleAt C.model 1)).card) := by
  classical
  obtain ⟨idx, hA, hc⟩ := hreg
  have inj : ∀ l m : Fin 3, angleAt C.model l = angleAt C.model m → l = m := by
    intro l m h
    fin_cases l <;> fin_cases m <;> first
      | rfl
      | exact absurd h h01 | exact absurd h.symm h01
      | exact absurd h h02 | exact absurd h.symm h02
      | exact absurd h h12 | exact absurd h.symm h12
  have key : ∀ l : Fin 3, (Finset.univ.filter (fun p : Fin N × Fin 3 =>
        (C.tile p.1).pts p.2 = X ∧ angleAt (C.tile p.1) p.2 = angleAt C.model l)).card = cntR C idx X l := by
    intro l
    unfold cntR
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx, ha⟩
      exact ⟨hx, inj _ _ (by rw [hA]; exact ha)⟩
    · rintro ⟨hx, ha⟩
      exact ⟨hx, by rw [← hA, ha]⟩
  rw [key 0, key 1]
  exact hc X

/-! ## the instance and the negation -/

/-- A regular tiling of `oct4` with the labels `(α₀, β₀, π/4)`; printed (v) holds for these labels (`q = 1/2`).
Existence is `Wk59.thm21_exist_v_both` (Laczkovich's case (v) construction). -/
theorem oct4_tiling : ∃ (N : ℕ) (T : PolyTiling N 8), T.P = oct4 ∧ RegularPQ T.C ∧
    angleAt T.C.model 0 = al ∧ angleAt T.C.model 1 = be ∧ angleAt T.C.model 2 = Real.pi / 4 ∧ Concl5P T.C T.P := by
  obtain ⟨N, T, hP, hreg, g0, g1, g2, -⟩ := Erdos634.Draft.Wk59.thm21_exist_v_both (M := 8) (k := 4) rfl le_rfl oct4 oct4_rat
    al be (Real.pi / 4) al_pos be_pos (by unfold Erdos634.Draft.Wk89.be; ring)
    (fun i => by rw [oct4_angle]; unfold Erdos634.Draft.Wk89.be; ring) oct4_symm (1 / 2) q_eq 0 false
    (fun n => oct4.side (0 + Fin.ofNat 8 n)) (fun n => by simp) oct4_data.1 oct4_data.2
  refine ⟨N, T, hP, hreg, g0, g1, g2, ?_⟩
  rw [hP]
  refine ⟨4, rfl, le_rfl, oct4_rat, fun i => ?_, oct4_symm, 1 / 2, ?_, 0, false,
    fun n => oct4.side (0 + Fin.ofNat 8 n), fun n => by simp, oct4_data.1, oct4_data.2⟩
  · rw [oct4_angle, g0, g1]; unfold Erdos634.Draft.Wk89.be; ring
  · rw [g0, g1]; exact q_eq

/-- **The explicit counterexample.**  A regular tiling of the octagon `oct4` by congruent triangles with labels
`α = β₀`, `β = α₀`, `γ = π/4` (pairwise different; the printed hypothesis holds counted by value) for which none of (i)-(ix) holds
with (v) as printed.  The same tiling with `α, β` interchanged is regular and satisfies printed (v). -/
theorem thm21_fixed_labels_counterexample :
    ∃ (N : ℕ) (T : PolyTiling N 8), T.P = oct4 ∧
      angleAt T.C.model 0 = be ∧ angleAt T.C.model 1 = al ∧ angleAt T.C.model 2 = Real.pi / 4 ∧
      (be ≠ al ∧ be ≠ Real.pi / 4 ∧ al ≠ Real.pi / 4) ∧
      RegularPQ T.C ∧
      (∀ X : Plane,
        (open Classical in (Finset.univ.filter (fun p : Fin N × Fin 3 =>
          (T.C.tile p.1).pts p.2 = X ∧ angleAt (T.C.tile p.1) p.2 = be)).card) =
        (open Classical in (Finset.univ.filter (fun p : Fin N × Fin 3 =>
          (T.C.tile p.1).pts p.2 = X ∧ angleAt (T.C.tile p.1) p.2 = al)).card)) ∧
      ¬ Thm21ConclP T.C T.P ∧
      (RegularPQ (relabel T.C sw01) ∧ Concl5P (relabel T.C sw01) T.P) := by
  obtain ⟨N, T, hP, hreg, g0, g1, g2, h5⟩ := oct4_tiling
  have s0 : angleAt (relabel T.C sw01).model 0 = be := by rw [relabel_sw_angle0, g1]
  have s1 : angleAt (relabel T.C sw01).model 1 = al := by rw [relabel_sw_angle1, g0]
  have s2 : angleAt (relabel T.C sw01).model 2 = Real.pi / 4 := by
    have e : sw01 2 = 2 := by unfold Erdos634.Draft.LaczFormal.RG.sw01; decide
    rw [relabel_angleAt, e, g2]
  have hreg' : RegularPQ (relabel T.C sw01) := regularPQ_sw01 hreg
  let T' : PolyTiling N 8 := ⟨relabel T.C sw01, T.P, T.region_eq⟩
  refine ⟨N, T', hP, s0, s1, s2, ⟨alpha_ne_beta.symm, be_ne_quarter, al_ne_quarter⟩, hreg', ?_, ?_, ?_⟩
  · intro X
    have h := regular_by_value (relabel T.C sw01) hreg'
      (by rw [s0, s1]; exact alpha_ne_beta.symm) (by rw [s0, s2]; exact be_ne_quarter)
      (by rw [s1, s2]; exact al_ne_quarter) X
    rw [s0, s1] at h
    exact h
  · show ¬ Thm21ConclP (relabel T.C sw01) T.P
    rw [hP]; exact not_conclP _ s0 s1 s2
  · show RegularPQ (relabel (relabel T.C sw01) sw01) ∧ Concl5P (relabel (relabel T.C sw01) sw01) T.P
    refine ⟨regularPQ_sw01 hreg', ?_⟩
    obtain ⟨k, hM, hk, hR, hang, hsym, q, hq, rest⟩ := h5
    have t0 : angleAt (relabel (relabel T.C sw01) sw01).model 0 = angleAt T.C.model 0 := by
      rw [relabel_sw_angle0, s1, g0]
    have t1 : angleAt (relabel (relabel T.C sw01) sw01).model 1 = angleAt T.C.model 1 := by
      rw [relabel_sw_angle1, s0, g1]
    refine ⟨k, hM, hk, hR, fun i => ?_, hsym, q, ?_, rest⟩
    · rw [t0, t1]; exact hang i
    · rw [t0, t1]; exact hq

/-- Theorem 2.1 of DCG 48 (2012) read with the labels fixed as printed: for EVERY labelling `(α, β, γ)` of the model that meets the
printed hypothesis (equal numbers of `α` and `β` at each point), one of (i)-(ix) holds, with `q = sin α / sin β` in (v). -/
def Thm21PrintedFixedLabels : Prop :=
  ∀ (N M : ℕ) [NeZero M] (T : PolyTiling N M), RegularPQ T.C → Thm21ConclP T.C T.P

/-- **The statement with the labels fixed as printed is false** (case (v)).  The corrected form, with `α, β` possibly interchanged,
holds: `RG.theorem21_unconditional_printed_v`. -/
theorem not_thm21PrintedFixedLabels : ¬ Thm21PrintedFixedLabels := by
  intro H
  obtain ⟨N, T, -, -, -, -, -, hreg, -, hno, -⟩ := thm21_fixed_labels_counterexample
  exact hno (H N 8 T hreg)

end Erdos634.Draft.Wk107

#print axioms Erdos634.Draft.Wk107.not_comm_sin
#print axioms Erdos634.Draft.Wk107.not_c5
#print axioms Erdos634.Draft.Wk107.not_conclP
#print axioms Erdos634.Draft.Wk107.thm21_fixed_labels_counterexample
#print axioms Erdos634.Draft.Wk107.not_thm21PrintedFixedLabels
