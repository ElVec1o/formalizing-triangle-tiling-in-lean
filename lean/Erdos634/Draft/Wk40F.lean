import Mathlib
import Erdos634.Draft.Wk40D
import Erdos634.Draft.Wk40E
import Erdos634.Draft.Wk24DMThm31Print

/-!
# Wk40F: DCG 48 (2012), Theorem 2.1 (iv), existence part: the statement as printed, with witnesses and controls

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, Theorem 2.1 (iv), p. 333 (statement) and p. 334-335 (existence: "See Theorem 3.1 of [2]", i.e. Discrete Math. 140 (1995),
Theorem 3.1); framework `LaczFormalThm21Def` (Beeson, Beeson-Zhang).

PRINTED STATEMENT (p. 334, sentence before (i)): in each case (with the possible exception of (ix)), whenever the polygon `A` and the angles `alpha, beta, gamma` satisfy the conditions, `A`
has a regular tiling with congruent triangles of angles `alpha, beta, gamma`.  Case (iv): `A` is a regular triangle, `gamma = pi/3` or `gamma = 2 pi/3`, and `sin alpha, sin beta, sin gamma` are
pairwise commensurable.  Existence proof printed: "(iv) See Theorem 3.1 of [2]."

LEAN (`thm21_exist_iv`): `P : ConvPoly 3` with all sides equal (the repo's "regular triangle", as in `Concl4`); reals `alpha, beta > 0`, `gamma` with `alpha + beta + gamma = pi` (the angles of a
triangle); `gamma in {pi/3, 2 pi/3}`; the three pairs of sines commensurable (`Comm`): there is a `PolyTiling N 3` of `P` (region = `P.carrier`, `N` congruent tiles) with `RegularPQ`, whose model
has the angles `alpha, beta, gamma` at the vertices `0, 1, 2`, and `Concl4` holds.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.TilePlacement Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal.RG
  Erdos634.LaczL35 Erdos634.LaczL22 Erdos634.Laczkovich9z Erdos634.Draft.Wk24DMThm31Print EuclideanGeometry

namespace Erdos634.Draft.Wk40

/-- **Theorem 2.1 (iv), existence (Laczkovich, DCG 48 (2012), p. 334-335).** -/
theorem thm21_exist_iv (P : ConvPoly 3) (hside : ∀ i, P.side i = P.side 0)
    (α β γ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hsum : α + β + γ = Real.pi)
    (hγ : γ = Real.pi / 3 ∨ γ = 2 * Real.pi / 3)
    (hab : Comm (Real.sin α) (Real.sin β)) (hbg : Comm (Real.sin β) (Real.sin γ)) (hag : Comm (Real.sin α) (Real.sin γ)) :
    ∃ (N : ℕ) (T : PolyTiling N 3), T.P = P ∧ RegularPQ T.C ∧ angleAt T.C.model 0 = α ∧ angleAt T.C.model 1 = β ∧
      angleAt T.C.model 2 = γ ∧ Concl4 T.C T.P := by
  have key : ∃ (N : ℕ) (T : PolyTiling N 3), T.P = P ∧ RegularPQ T.C ∧ angleAt T.C.model 0 = α ∧ angleAt T.C.model 1 = β ∧
      angleAt T.C.model 2 = γ := by
    by_cases hne : α = Real.pi / 3 ∧ β = Real.pi / 3
    · exact thm21_exist_iv_equi P hside α β γ hne.1 hne.2 hsum
    · exact thm21_exist_iv_gen P hside α β γ hα hβ hsum hγ hab hbg hag hne
  obtain ⟨N, T, hP, hreg, h0, h1, h2⟩ := key
  refine ⟨N, T, hP, hreg, h0, h1, h2, ?_⟩
  rw [hP]
  refine ⟨rfl, hside, by rw [h2]; exact hγ, ?_⟩
  unfold SinComm
  rw [h0, h1, h2]
  exact ⟨hab, hbg, hag⟩

/-! ### witnesses: the hypotheses are satisfiable (a regular triangle, two tiles) -/

theorem tri_hside : ∀ i, triPoly.side i = triPoly.side 0 := fun i => by rw [tri_side, tri_side]

/-- equilateral tile `(pi/3, pi/3, pi/3)` on the regular triangle `triPoly`. -/
theorem thm21_exist_iv_wit_equi :
    ∃ (N : ℕ) (T : PolyTiling N 3), T.P = triPoly ∧ RegularPQ T.C ∧ angleAt T.C.model 0 = Real.pi / 3 ∧
      angleAt T.C.model 1 = Real.pi / 3 ∧ angleAt T.C.model 2 = Real.pi / 3 ∧ Concl4 T.C T.P := by
  have hpi := Real.pi_pos
  exact thm21_exist_iv triPoly tri_hside (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) (by positivity) (by positivity)
    (by ring) (Or.inl rfl) ⟨1, 1, one_pos, one_pos, by ring⟩ ⟨1, 1, one_pos, one_pos, by ring⟩ ⟨1, 1, one_pos, one_pos, by ring⟩

theorem sin_rel (R : RTri) :
    Real.sin (vang R.Δ 0) * R.b = Real.sin (vang R.Δ 1) * R.a ∧ Real.sin (vang R.Δ 1) * R.c = Real.sin (vang R.Δ 2) * R.b := by
  have h1 := EuclideanGeometry.law_sin (R.Δ.pts 1) (R.Δ.pts 0) (R.Δ.pts 2)
  have h2 := EuclideanGeometry.law_sin (R.Δ.pts 2) (R.Δ.pts 1) (R.Δ.pts 0)
  have d1 : dist (R.Δ.pts 0) (R.Δ.pts 2) = R.b := by rw [dist_comm]; exact R.hb
  have d2 : dist (R.Δ.pts 2) (R.Δ.pts 1) = R.a := by rw [dist_comm]; exact R.ha
  have d3 : dist (R.Δ.pts 1) (R.Δ.pts 0) = R.c := by rw [dist_comm]; exact R.hc
  rw [d1, d2] at h1
  rw [d3, d1] at h2
  exact ⟨h1, h2⟩

theorem pos_of_cos_lt_one {x : ℝ} (h0 : 0 ≤ x) (hc : Real.cos x < 1) : 0 < x := by
  rcases h0.lt_or_eq with h | h
  · exact h
  · rw [← h] at hc; simp at hc

/-- a NON-equilateral tile: the rational triangle `(a, b, c) = (5, 7, 8)`, `gamma = pi/3` at the vertex 1, on the regular triangle `triPoly`. -/
theorem thm21_exist_iv_wit_578 :
    ∃ (R : RTri) (N : ℕ) (T : PolyTiling N 3), R.a = 5 ∧ R.b = 7 ∧ R.c = 8 ∧ vang R.Δ 0 ≠ Real.pi / 3 ∧ T.P = triPoly ∧ RegularPQ T.C ∧
      angleAt T.C.model 0 = vang R.Δ 0 ∧ angleAt T.C.model 1 = vang R.Δ 2 ∧ angleAt T.C.model 2 = Real.pi / 3 ∧ Concl4 T.C T.P := by
  obtain ⟨R, ra, rb, rc⟩ := exists_RTri_rat 5 7 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hpi := Real.pi_pos
  have c0 : Real.cos (vang R.Δ 0) = 11 / 14 := by
    rw [Erdos634.Draft.Wk22EquiInf.cos_vang0, ra, rb, rc]; norm_num
  have c1 : Real.cos (vang R.Δ 1) = 1 / 2 := by
    rw [Erdos634.Draft.Wk22EquiInf.cos_vang1, ra, rb, rc]; norm_num
  have c2 : Real.cos (vang R.Δ 2) = 1 / 7 := by
    rw [Erdos634.LaczThm33If.cos_vang2, ra, rb, rc]; norm_num
  have hz : vang R.Δ 1 = Real.pi / 3 :=
    angle_eq_of_cos (angle_nonneg _ _ _) (angle_le_pi _ _ _) (by positivity) (by linarith) (by rw [c1, Real.cos_pi_div_three])
  have p0 : 0 < vang R.Δ 0 := pos_of_cos_lt_one (angle_nonneg _ _ _) (by rw [c0]; norm_num)
  have p2 : 0 < vang R.Δ 2 := pos_of_cos_lt_one (angle_nonneg _ _ _) (by rw [c2]; norm_num)
  have hne : vang R.Δ 0 ≠ Real.pi / 3 := by
    intro h
    rw [h, Real.cos_pi_div_three] at c0
    norm_num at c0
  obtain ⟨s1, s2⟩ := sin_rel R
  rw [ra, rb] at s1
  rw [rb, rc] at s2
  have hsum : vang R.Δ 0 + vang R.Δ 2 + vang R.Δ 1 = Real.pi := by linarith [vang_sum R.Δ]
  obtain ⟨N, T, hP, hreg, h0, h1, h2, hc4⟩ := thm21_exist_iv triPoly tri_hside (vang R.Δ 0) (vang R.Δ 2) (vang R.Δ 1) p0 p2 hsum
    (Or.inl hz)
    ⟨56, 35, by norm_num, by norm_num, by push_cast at s1 s2 ⊢; push_cast; linear_combination 8 * s1 + 5 * s2⟩
    ⟨7, 8, by norm_num, by norm_num, by push_cast at s1 s2 ⊢; push_cast; linear_combination (-1 : ℝ) * s2⟩
    ⟨7, 5, by norm_num, by norm_num, by push_cast at s1 s2 ⊢; push_cast; linear_combination s1⟩
  exact ⟨R, N, T, ra, rb, rc, hne, hP, hreg, h0, h1, by rw [h2, hz], hc4⟩

/-! ### controls -/

/-- the conclusion `Concl4` forces the hypotheses of (iv) (so they cannot be weakened to something the conclusion does not already give). -/
theorem concl4_forces_hyp {N M : ℕ} [NeZero M] (C : CongruentRegionDissection N) (P : ConvPoly M) (h : Concl4 C P) :
    M = 3 ∧ (∀ i, P.side i = P.side 0) ∧ (angleAt C.model 2 = Real.pi / 3 ∨ angleAt C.model 2 = 2 * Real.pi / 3) ∧ SinComm C := h

/-- the exclusion `(alpha, beta) != (pi/3, pi/3)` is needed by the angle-sum argument: for the equilateral tile `alpha` IS a rational multiple of `pi`. -/
theorem not_rat_pi_needs_hne : ∃ r : ℚ, Real.pi / 3 = (r : ℝ) * Real.pi := ⟨1 / 3, by push_cast; ring⟩

/-- a regular triangle with all sides equal cannot carry `Concl4` once one side differs (the equal-sides hypothesis is not removable). -/
theorem concl4_needs_equal_sides {N : ℕ} (C : CongruentRegionDissection N) (P : ConvPoly 3) (i : Fin 3)
    (h : P.side i ≠ P.side 0) : ¬ Concl4 C P := fun hc => h (hc.2.1 i)

end Erdos634.Draft.Wk40

#print axioms Erdos634.Draft.Wk40.thm21_exist_iv
#print axioms Erdos634.Draft.Wk40.thm21_exist_iv_wit_equi
#print axioms Erdos634.Draft.Wk40.thm21_exist_iv_wit_578
