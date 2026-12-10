import Mathlib
import Erdos634.Draft.LaczFormalThm33if3
import Erdos634.Draft.LaczFormalTransport
import Erdos634.Draft.Wk22EquiInf

/-!
# Wk24DMThm31Print: Laczkovich, Discrete Math. 140 (1995), Theorem 3.1 in the literal one-theorem `scaleTri` form (2026-11-22)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Math. 140 (1995) 79-94, Theorem 3.1, Lemma 2.2, Lemma 2.1), Beeson, Beeson-Zhang, Zhang.

Printed Theorem 3.1: "Let Delta be a rational triangle with angles alpha, beta, gamma such that beta = pi/3 or beta = 2 pi/3.  Then the equilateral triangle can be dissected into
congruent triangles similar to Delta."

Existing Lean (`LaczThm33If.thm33_if_rtri_pi3`, `thm33_if_rtri_2pi3`): two vertex-specific theorems (pi/3 at vertex 1, 2 pi/3 at vertex 2), conclusion `Thm33If x y z` = a congruent
dissection of an equilateral triangle whose tile has angles `x, y, z` in some order.  The read (`READ_LACZ_DM-Thm3.1`) named the missing literal wrapper: the disjunction at ONE vertex,
and "similar to Delta" as an actual similarity (the model congruent to a scaled copy of `Delta`) instead of an angle set.  This leaf supplies both:

* `swapR`: the relabelling of a rational triangle exchanging the vertices 1 and 2 (sides `(a, c, b)`), still an `RTri`.
* `sim_scale_of_angles`: if the tile angles of a congruent dissection are the angles of a triangle `T` (some vertex correspondence), the model is congruent to `scaleTri r T` for some `r > 0`
  (SSS after `LaczTransport.sim_of_angles`).
* `thm31_print`: `R : RTri` with `vang R.Delta 1 = pi/3 \\/ vang R.Delta 1 = 2 pi/3` gives `N`, a `CongruentDissection N` of an equilateral triangle, and `r > 0` with
  `D.model.Congruent (scaleTri r _ R.Delta)`.  The vertex `beta` is the vertex 1 in both cases (the angle `beta` is the middle one of `(alpha, beta, gamma)` = vertices `(0, 1, 2)`).
* `thm31_witness_pi3`, `thm31_witness_2pi3`: the hypotheses are satisfiable on both branches: the rational triangle with sides `(a, b, c) = (5, 7, 8)` has `beta = pi/3` at the vertex 1
  (`cos beta = (a^2 + c^2 - b^2) / (2 a c) = 1/2`), the rational triangle `(3, 7, 5)` has `beta = 2 pi/3` at the vertex 1 (`cos beta = -1/2`); `thm31_print` applies to both.
-/

open Erdos634.Draft.LaczFormal Erdos634.Draft.TheoremPConditional Erdos634.Geometry Erdos634.LaczL22 Erdos634.LaczL35 Erdos634.Realizable Erdos634.LaczThm33If EuclideanGeometry

namespace Erdos634.Draft.Wk24DMThm31Print

/-- relabel a rational triangle by exchanging the vertices 1 and 2: the sides `(a, b, c)` become `(a, c, b)`. -/
noncomputable def swapR (R : RTri) : RTri where
  Δ := permT R.Δ (Equiv.swap 1 2)
  a := R.a
  b := R.c
  c := R.b
  ha := by
    have s1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
    have s2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
    show dist (R.Δ.pts (Equiv.swap 1 2 1)) (R.Δ.pts (Equiv.swap 1 2 2)) = R.a
    rw [s1, s2, dist_comm]; exact R.ha
  hb := by
    have s1 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
    have s2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
    show dist (R.Δ.pts (Equiv.swap 1 2 2)) (R.Δ.pts (Equiv.swap 1 2 0)) = R.c
    rw [s1, s2, dist_comm]; exact R.hc
  hc := by
    have s1 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
    have s2 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
    show dist (R.Δ.pts (Equiv.swap 1 2 0)) (R.Δ.pts (Equiv.swap 1 2 1)) = R.b
    rw [s1, s2, dist_comm]; exact R.hb
  pa := R.pa
  pb := R.pc
  pc := R.pb

theorem permT_congruent (T : Tri) (σ : Equiv.Perm (Fin 3)) : (permT T σ).Congruent T :=
  ⟨IsometryEquiv.refl _, σ, fun k => rfl⟩

/-- **A tile with the angles of `T` is similar to `T`**, in the `scaleTri` form. -/
theorem sim_scale_of_angles {N : ℕ} (D : CongruentDissection N) (T : Tri)
    (h : TileAngles D (T.angleAt 0) (T.angleAt 1) (T.angleAt 2)) :
    ∃ (r : ℝ) (hr : 0 < r), D.model.Congruent (scaleTri r hr.ne' T) := by
  obtain ⟨σ, h0, h1, h2⟩ := h
  have hang : ∀ k : Fin 3, D.model.angleAt (σ k) = T.angleAt k := by
    intro k; fin_cases k
    · exact h0
    · exact h1
    · exact h2
  have e1 : ∠ (T.pts 0) (T.pts 1) (T.pts 2) = ∠ ((permT D.model σ).pts 0) ((permT D.model σ).pts 1) ((permT D.model σ).pts 2) := by
    rw [ang1, ang1, vang_permT]
    exact (hang 1).symm
  have e2 : ∠ (T.pts 1) (T.pts 2) (T.pts 0) = ∠ ((permT D.model σ).pts 1) ((permT D.model σ).pts 2) ((permT D.model σ).pts 0) := by
    rw [ang2, ang2, vang_permT]
    exact (hang 2).symm
  obtain ⟨r, hr, hdist⟩ := Erdos634.LaczTransport.sim_of_angles T (permT D.model σ) 0 1 2 (by decide) (by decide) (by decide) e1 e2
  refine ⟨r, hr, ?_⟩
  have hc : (scaleTri r hr.ne' T).Congruent (permT D.model σ) := by
    refine Erdos634.SssCongruent.congruent_of_dist (fun i j => ?_)
    rw [scaleTri_pts, scaleTri_pts, dist_homothety, abs_of_pos hr, hdist]
  exact ((hc.trans (permT_congruent D.model σ)).symm)

/-- **Printed Laczkovich Theorem 3.1** (Discrete Math. 140 (1995)): for a rational triangle `Delta` with `beta = pi/3` or `beta = 2 pi/3` (the angle at the vertex 1), the equilateral triangle
is dissected into congruent triangles similar to `Delta` (the model is congruent to a scaled copy of `Delta`). -/
theorem thm31_print (R : RTri) (hβ : vang R.Δ 1 = Real.pi / 3 ∨ vang R.Δ 1 = 2 * Real.pi / 3) :
    ∃ (N : ℕ) (D : CongruentDissection N), Equilateral D ∧
      ∃ (r : ℝ) (hr : 0 < r), D.model.Congruent (scaleTri r hr.ne' R.Δ) := by
  rcases hβ with h | h
  · obtain ⟨N, D, hE, hT⟩ := thm33_if_rtri_pi3 R h
    exact ⟨N, D, hE, sim_scale_of_angles D R.Δ hT⟩
  · have hz : vang (swapR R).Δ 2 = 2 * Real.pi / 3 := by
      show vang (permT R.Δ (Equiv.swap 1 2)) 2 = _
      rw [vang_permT]
      have : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
      rw [this]; exact h
    obtain ⟨N, D, hE, hT⟩ := thm33_if_rtri_2pi3 (swapR R) hz
    refine ⟨N, D, hE, sim_scale_of_angles D R.Δ ?_⟩
    have a0 : vang (swapR R).Δ 0 = vang R.Δ 0 := by
      show vang (permT R.Δ (Equiv.swap 1 2)) 0 = _
      rw [vang_permT]
      have : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
      rw [this]
    have a1 : vang (swapR R).Δ 1 = vang R.Δ 2 := by
      show vang (permT R.Δ (Equiv.swap 1 2)) 1 = _
      rw [vang_permT]
      have : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
      rw [this]
    have a2 : vang (swapR R).Δ 2 = vang R.Δ 1 := by
      show vang (permT R.Δ (Equiv.swap 1 2)) 2 = _
      rw [vang_permT]
      have : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
      rw [this]
    rw [a0, a1, a2] at hT
    exact (TileAngles.swap23 hT)

/-- the `pi/3` branch is non-vacuous: the rational triangle `(5, 7, 8)`. -/
theorem thm31_witness_pi3 : ∃ R : RTri, R.a = 5 ∧ R.b = 7 ∧ R.c = 8 ∧ vang R.Δ 1 = Real.pi / 3 ∧
    ∃ (N : ℕ) (D : CongruentDissection N), Equilateral D ∧
      ∃ (r : ℝ) (hr : 0 < r), D.model.Congruent (scaleTri r hr.ne' R.Δ) := by
  obtain ⟨R, ra, rb, rc⟩ := exists_RTri_rat 5 7 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hk : Real.cos (vang R.Δ 1) = 1 / 2 := by
    rw [Erdos634.Draft.Wk22EquiInf.cos_vang1, ra, rb, rc]; norm_num
  have hpi := Real.pi_pos
  have hz : vang R.Δ 1 = Real.pi / 3 :=
    angle_eq_of_cos (angle_nonneg _ _ _) (angle_le_pi _ _ _) (by positivity) (by linarith) (by rw [hk, Real.cos_pi_div_three])
  exact ⟨R, ra, rb, rc, hz, thm31_print R (Or.inl hz)⟩

/-- the `2 pi/3` branch (angle at the vertex 1) is non-vacuous: the rational triangle `(3, 7, 5)`. -/
theorem thm31_witness_2pi3 : ∃ R : RTri, R.a = 3 ∧ R.b = 7 ∧ R.c = 5 ∧ vang R.Δ 1 = 2 * Real.pi / 3 ∧
    ∃ (N : ℕ) (D : CongruentDissection N), Equilateral D ∧
      ∃ (r : ℝ) (hr : 0 < r), D.model.Congruent (scaleTri r hr.ne' R.Δ) := by
  obtain ⟨R, ra, rb, rc⟩ := exists_RTri_rat 3 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hk : Real.cos (vang R.Δ 1) = -1 / 2 := by
    rw [Erdos634.Draft.Wk22EquiInf.cos_vang1, ra, rb, rc]; norm_num
  have hcos2 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  have hpi := Real.pi_pos
  have hz : vang R.Δ 1 = 2 * Real.pi / 3 :=
    angle_eq_of_cos (angle_nonneg _ _ _) (angle_le_pi _ _ _) (by positivity) (by linarith) (by rw [hk, hcos2])
  exact ⟨R, ra, rb, rc, hz, thm31_print R (Or.inr hz)⟩

end Erdos634.Draft.Wk24DMThm31Print

#print axioms Erdos634.Draft.Wk24DMThm31Print.thm31_witness_pi3
#print axioms Erdos634.Draft.Wk24DMThm31Print.thm31_witness_2pi3
#print axioms Erdos634.Draft.Wk24DMThm31Print.swapR
#print axioms Erdos634.Draft.Wk24DMThm31Print.sim_scale_of_angles
#print axioms Erdos634.Draft.Wk24DMThm31Print.thm31_print
