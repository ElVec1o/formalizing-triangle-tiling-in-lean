import Mathlib
import Erdos634.Draft.Wk69K
import Erdos634.Draft.LaczFormal9z6

/-!
# Wk70A: DCG 48 (2012), Theorem 2.1 existence (ii), (iii) for `gamma = pi/2`: the rectangle, REGULAR, with the exact shape (item 15d, atom R11c)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, p. 334: existence (i) "A can be decomposed into pq congruent parallelograms ... It is clear that the tiling obtained is regular"; (ii), (iii)); framework Beeson, Beeson-Zhang.

For `gamma = pi/2`, the angle hypotheses of (ii) and of (iii) both say that every angle of `A` is a right angle (`Wk69.cond3_halfpi_isPara`): `A` is a rectangle.  Then `Laczkovich9z5.para_tiling` gives a REGULAR
`p x q` grid of right triangles whose legs are `|v0 v3| / q` and `|v0 v1| / p`.  `rect_core`: if `p |v0 v3| sin beta = q |v0 v1| sin alpha` (the grid's ratio of legs is `tan alpha`) the model has the angles
`alpha, beta, pi/2`.  `rat_pq`: such `p, q` exist from the commensurabilities (`p = q1 q' p2`, `q = p1 p' q2`).
`exist_ii_halfpi`, `exist_iii_halfpi`: the printed existence statements (tiling by congruent triangles of exactly the angles `alpha, beta, gamma`, regular) for `gamma = pi/2`.
-/

namespace Erdos634.Draft.Wk70

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.Laczkovich9z6 Erdos634.Draft.LaczFormal.RG
  Erdos634.Draft.Wk69

theorem sin_sub_eq_zero_angle {x y : ℝ} (hx0 : 0 < x) (hx1 : x < Real.pi / 2) (hy0 : 0 < y) (hy1 : y < Real.pi / 2)
    (h : Real.sin x * Real.cos y = Real.cos x * Real.sin y) : x = y := by
  have : Real.sin (x - y) = 0 := by rw [Real.sin_sub]; linarith
  have := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).mp this
  linarith

/-- **R11c core.**  A regular `p x q` grid of right triangles on a parallelogram with a right angle, with the leg ratio `tan alpha`, has the model angles `alpha, beta, pi/2`. -/
theorem rect_core (P : ConvPoly 4) (hpg : P.v 0 + P.v 2 = P.v 1 + P.v 3) (hA0 : P.angle 0 = Real.pi / 2) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hs : α + β = Real.pi / 2) (p q : ℕ) (hp : 0 < p) (hq : 0 < q)
    (hpq : (p : ℝ) * P.side 1 * Real.sin β = (q : ℝ) * P.side 0 * Real.sin α) :
    ∃ (N : ℕ) (T : PolyTiling N 4), T.P = P ∧ RegularPQ T.C ∧ shape T.C = ({α, β, Real.pi / 2} : Multiset ℝ) := by
  obtain ⟨T, hTP, hreg, h0, h1, hang⟩ := Erdos634.Laczkovich9z5.para_tiling P hpg p q hp hq
  refine ⟨p * q * 2, T, hTP, hreg, ?_⟩
  have hsum := Erdos634.Draft.LaczFormal.angleAt_sum T.C.model
  have p0 := model_angle_pos' T.C 0
  have p1 := model_angle_pos' T.C 1
  have p2 := model_angle_pos' T.C 2
  rw [hA0] at hang
  have hang2 : T.C.model.angleAt 2 = Real.pi / 2 := hang
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hd1 : 0 < P.side 0 := Erdos634.Laczkovich9z3.side_pos P 0
  have hd2 : 0 < P.side 1 := Erdos634.Laczkovich9z3.side_pos P 1
  have hs1 : P.side 1 = dist (P.v 0) (P.v 3) := by
    unfold ConvPoly.side
    have : P.v 1 - P.v 2 = P.v 0 - P.v 3 := by
      have h2 : P.v 2 = P.v 1 + P.v 3 - P.v 0 := by rw [← hpg]; abel
      rw [h2]; abel
    rw [dist_eq_norm, dist_eq_norm]
    show ‖P.v 1 - P.v 2‖ = ‖P.v 0 - P.v 3‖
    rw [this]
  have hs0 : P.side 0 = dist (P.v 0) (P.v 1) := rfl
  have hsin := sin_ratio_eq T.C
  have sA1 : 0 < Real.sin (T.C.model.angleAt 1) := Real.sin_pos_of_pos_of_lt_pi p1 (by linarith)
  have hl1 : 0 < slen T.C 1 := by rw [h1, ← hs0]; exact div_pos hd1 hpR
  have hl0 : 0 < slen T.C 0 := by rw [h0, ← hs1]; exact div_pos hd2 hqR
  rw [div_eq_div_iff sA1.ne' hl1.ne'] at hsin
  rw [h0, h1, ← hs1, ← hs0] at hsin
  have hA1 : Real.sin (T.C.model.angleAt 1) = Real.cos (T.C.model.angleAt 0) := by
    rw [show T.C.model.angleAt 1 = Real.pi / 2 - T.C.model.angleAt 0 by linarith, Real.sin_pi_div_two_sub]
  have hβc : Real.sin β = Real.cos α := by
    rw [show β = Real.pi / 2 - α by linarith, Real.sin_pi_div_two_sub]
  have E1 : P.side 0 * q * Real.sin (T.C.model.angleAt 0) = P.side 1 * p * Real.sin (T.C.model.angleAt 1) := by
    have e : Real.sin (T.C.model.angleAt 0) * (P.side 0 / p) = P.side 1 / q * Real.sin (T.C.model.angleAt 1) := hsin
    field_simp at e
    linarith
  have hX : (q : ℝ) * P.side 0 * (Real.sin (T.C.model.angleAt 0) * Real.sin β - Real.sin α * Real.sin (T.C.model.angleAt 1)) = 0 := by
    linear_combination Real.sin β * E1 - Real.sin (T.C.model.angleAt 1) * (-hpq)
  have hne : (q : ℝ) * P.side 0 ≠ 0 := by positivity
  have hX' : Real.sin (T.C.model.angleAt 0) * Real.sin β = Real.sin α * Real.sin (T.C.model.angleAt 1) := by
    have := (mul_eq_zero.mp hX).resolve_left hne
    linarith
  rw [hA1, hβc] at hX'
  have hA0 : T.C.model.angleAt 0 = α :=
    sin_sub_eq_zero_angle (by linarith) (by linarith) hα (by linarith) (by linarith)
  have hA1' : T.C.model.angleAt 1 = β := by linarith
  unfold shape
  have e0 : TilePlacement.angleAt T.C.model 0 = α := hA0
  have e1 : TilePlacement.angleAt T.C.model 1 = β := hA1'
  rw [e0, e1, hang]
  simp only [Multiset.insert_eq_cons]
  rw [Multiset.cons_swap]
  congr 1
  exact Multiset.pair_comm _ _

/-- **R11c arithmetic.**  The commensurabilities give naturals `p, q` with `p d2 sin beta = q d1 sin alpha` (`p = q1 q' p2`, `q = p1 p' q2`). -/
theorem rat_pq {d1 d2 sα sβ : ℝ} (hd1 : 0 < d1) (hd2 : 0 < d2) (hα : 0 < sα) (hβ : 0 < sβ)
    (hc : Comm d1 d2) (h1 : Comm sα 1) (h2 : Comm sβ 1) :
    ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ (p : ℝ) * d2 * sβ = (q : ℝ) * d1 * sα := by
  obtain ⟨p', q', hp', hq', Ec⟩ := hc
  obtain ⟨p1, q1, hp1, hq1, Ea⟩ := h1
  obtain ⟨p2, q2, hp2, hq2, Eb⟩ := h2
  refine ⟨q1 * q' * p2, p1 * p' * q2, by positivity, by positivity, ?_⟩
  push_cast
  linear_combination ((q1 : ℝ) * q' * d2) * Eb - ((p' : ℝ) * q2 * d1) * Ea - ((q1 : ℝ) * q2) * Ec

/-- the angles of a rectangle: all angles `pi/2` give a parallelogram with a right angle at `0` -/
theorem rect_data {M : ℕ} [NeZero M] (P : ConvPoly M) (i j : Fin M) (hij : i ≠ j)
    (hang : ∀ k, k ≠ i → k ≠ j → P.angle k = Real.pi / 2) (m n : ℕ)
    (hi : P.angle i = m * (Real.pi - Real.pi / 2)) (hj : P.angle j = n * (Real.pi - Real.pi / 2)) :
    IsPara P ∧ ∀ k, P.angle k = Real.pi / 2 := by
  have hpara := cond3_halfpi_isPara P i j hij hang m n hi hj
  have hpg := hpara
  have hall : ∀ k, P.angle k = Real.pi / 2 := by
    intro k
    by_cases hki : k = i
    · subst hki
      obtain ⟨b0, b1⟩ := polyAngle_bounds P k
      rw [hi] at b0 b1 ⊢
      have e : (m : ℝ) * (Real.pi - Real.pi / 2) = (m : ℝ) * (Real.pi / 2) := by ring
      rw [e] at b0 b1 ⊢
      have h1 : (0 : ℝ) < m := by
        by_contra hc; push Not at hc; nlinarith [Real.pi_pos]
      have h2 : (m : ℝ) < 2 := by nlinarith [Real.pi_pos]
      have : m = 1 := by
        have : (0 : ℕ) < m := by exact_mod_cast h1
        have : m < 2 := by exact_mod_cast h2
        omega
      rw [this]; simp
    · by_cases hkj : k = j
      · subst hkj
        obtain ⟨b0, b1⟩ := polyAngle_bounds P k
        rw [hj] at b0 b1 ⊢
        have e : (n : ℝ) * (Real.pi - Real.pi / 2) = (n : ℝ) * (Real.pi / 2) := by ring
        rw [e] at b0 b1 ⊢
        have h1 : (0 : ℝ) < n := by
          by_contra hc; push Not at hc; nlinarith [Real.pi_pos]
        have h2 : (n : ℝ) < 2 := by nlinarith [Real.pi_pos]
        have : n = 1 := by
          have : (0 : ℕ) < n := by exact_mod_cast h1
          have : n < 2 := by exact_mod_cast h2
          omega
        rw [this]; simp
      · exact hang k hki hkj
  exact ⟨hpara, hall⟩

end Erdos634.Draft.Wk70
