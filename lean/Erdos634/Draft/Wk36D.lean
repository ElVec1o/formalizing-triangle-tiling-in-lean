import Erdos634.Draft.Wk36A

/-!
# Wk36D: arithmetic and tile lemmas for the common tile (DCG 48 (2012), Theorem 2.1 (vi), (v) existence)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, existence proofs pp. 334-336: "it is easy to see that the tiling obtained is regular";
the passage from rational similarity ratios to ONE tile is replaced here by choosing the common tile at once).

* `tile_sas`: two triangles with the same two sides at vertex 2 and the same angle at vertex 2 are congruent vertex by vertex with equal corner angles.
* `angle_unique`: `α + β` and `sin α sin β'` data determine `α` (so the labelled tile is the one asked for).
* `rat_pos_ratio`: `sin α / sin β ∈ ℚ` gives positive naturals `r1, r2` with `sin α · r2 = r1 · sin β`.
* `common_unit`: pairwise commensurable positive reals are positive integer multiples of one unit.
-/

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.Draft.LaczFormal.Thm21 Erdos634.RegionDissection

namespace Erdos634.Draft.Wk36

theorem tile_dist_all {T U : Tri} (h01 : dist (T.pts 0) (T.pts 1) = dist (U.pts 0) (U.pts 1))
    (h12 : dist (T.pts 1) (T.pts 2) = dist (U.pts 1) (U.pts 2)) (h20 : dist (T.pts 2) (T.pts 0) = dist (U.pts 2) (U.pts 0)) :
    ∀ i j, dist (T.pts i) (T.pts j) = dist (U.pts i) (U.pts j) := by
  have htri : ∀ y : Fin 3, y = 0 ∨ y = 1 ∨ y = 2 := by decide
  intro i j
  rcases htri i with rfl | rfl | rfl <;> rcases htri j with rfl | rfl | rfl <;> simp_all [dist_comm]

/-- **SAS for model tiles.** -/
theorem tile_sas {T U : Tri} (h12 : dist (T.pts 1) (T.pts 2) = dist (U.pts 1) (U.pts 2))
    (h20 : dist (T.pts 2) (T.pts 0) = dist (U.pts 2) (U.pts 0)) (hA : angleAt T 2 = angleAt U 2) :
    T.Congruent U ∧ ∀ j, angleAt T j = angleAt U j := by
  have lawT := EuclideanGeometry.law_cos (V := Plane) (T.pts 0) (T.pts 2) (T.pts 1)
  have lawU := EuclideanGeometry.law_cos (V := Plane) (U.pts 0) (U.pts 2) (U.pts 1)
  have hAT : EuclideanGeometry.angle (V := Plane) (T.pts 0) (T.pts 2) (T.pts 1) = angleAt T 2 := rfl
  have hAU : EuclideanGeometry.angle (V := Plane) (U.pts 0) (U.pts 2) (U.pts 1) = angleAt U 2 := rfl
  rw [hAT] at lawT
  rw [hAU] at lawU
  have e1 : dist (T.pts 0) (T.pts 2) = dist (U.pts 0) (U.pts 2) := by rw [dist_comm, h20, dist_comm]
  have e2 : dist (T.pts 1) (T.pts 2) = dist (U.pts 1) (U.pts 2) := h12
  have e3 : dist (T.pts 2) (T.pts 1) = dist (U.pts 2) (U.pts 1) := by rw [dist_comm, h12, dist_comm]
  have hsq : dist (T.pts 0) (T.pts 1) * dist (T.pts 0) (T.pts 1) = dist (U.pts 0) (U.pts 1) * dist (U.pts 0) (U.pts 1) := by
    rw [lawT, lawU, e1, e2, hA]
  have h01 : dist (T.pts 0) (T.pts 1) = dist (U.pts 0) (U.pts 1) :=
    (mul_self_inj dist_nonneg dist_nonneg).mp hsq
  refine ⟨Erdos634.SssCongruent.congruent_of_dist_three h01 h12 h20, ?_⟩
  have hall := tile_dist_all h01 h12 h20
  intro j
  have hne : ∀ k : Fin 3, T.pts (k + 1) ≠ T.pts k ∧ T.pts (k + 2) ≠ T.pts k := by
    intro k
    constructor
    · intro h
      have hk := T.indep.injective h
      clear h
      revert hk; revert k; decide
    · intro h
      have hk := T.indep.injective h
      clear h
      revert hk; revert k; decide
  unfold angleAt cornerAngle
  exact Erdos634.Geometry.angle_of_sss (hall _ _) (hall _ _) (hall _ _) (hne j).1 (hne j).2

theorem angle_unique {α β α' β' : ℝ} (hα : 0 < α) (hβ : 0 < β) (hα' : 0 < α') (hβ' : 0 < β')
    (hsum : α + β = α' + β') (hlt : α + β < Real.pi) (hr : Real.sin α * Real.sin β' = Real.sin α' * Real.sin β) :
    α = α' := by
  have hσ : 0 < Real.sin (α + β) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hlt
  have hb : Real.sin β = Real.sin (α + β) * Real.cos α - Real.cos (α + β) * Real.sin α := by
    conv_lhs => rw [show β = (α + β) - α by ring]
    exact Real.sin_sub _ _
  have hb' : Real.sin β' = Real.sin (α + β) * Real.cos α' - Real.cos (α + β) * Real.sin α' := by
    conv_lhs => rw [show β' = (α + β) - α' by linarith]
    exact Real.sin_sub _ _
  have key : Real.sin (α + β) * Real.sin (α - α') = 0 := by
    rw [Real.sin_sub]
    rw [hb, hb'] at hr
    linear_combination hr
  have h0 : Real.sin (α - α') = 0 := by
    rcases mul_eq_zero.mp key with h | h
    · exact absurd h hσ.ne'
    · exact h
  have := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).mp h0
  linarith

theorem rat_pos_ratio {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hq : ∃ q : ℚ, x / y = q) :
    ∃ r1 r2 : ℕ, 0 < r1 ∧ 0 < r2 ∧ x * r2 = r1 * y := by
  obtain ⟨q, hq⟩ := hq
  have hqp : (0 : ℚ) < q := by
    have : (0 : ℝ) < q := by rw [← hq]; positivity
    exact_mod_cast this
  have hnum : 0 < q.num := Rat.num_pos.mpr hqp
  refine ⟨q.num.toNat, q.den, by omega, q.pos, ?_⟩
  have h1 : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hnum.le
  rw [h1]
  have hden : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.pos.ne'
  have hc : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
    rw [Rat.cast_def]
  rw [hc, div_eq_div_iff hy.ne' hden] at hq
  exact hq

theorem common_unit {s0 s1 s2 : ℝ} (h0 : 0 < s0) (c01 : Comm s0 s1) (c02 : Comm s0 s2) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ n0 n1 n2 : ℕ, 0 < n0 ∧ 0 < n1 ∧ 0 < n2 ∧ s0 = n0 * ε ∧ s1 = n1 * ε ∧ s2 = n2 * ε := by
  obtain ⟨p, q, hp, hq, hpq⟩ := c01
  obtain ⟨p', q', hp', hq', hpq'⟩ := c02
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hq'R : (0 : ℝ) < q' := by exact_mod_cast hq'
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = s0 / (q * q') := ⟨_, rfl⟩
  have hεp : 0 < ε := by rw [hε]; positivity
  have hε' : s0 = (q * q' : ℝ) * ε := by rw [hε]; field_simp
  refine ⟨ε, hεp, q * q', p * q', p' * q, by positivity, by positivity, by positivity, ?_, ?_, ?_⟩
  · push_cast; exact hε'
  · push_cast
    apply mul_left_cancel₀ hqR.ne'
    linear_combination (-1 : ℝ) * hpq + (p : ℝ) * hε'
  · push_cast
    apply mul_left_cancel₀ hq'R.ne'
    linear_combination (-1 : ℝ) * hpq' + (p' : ℝ) * hε'

end Erdos634.Draft.Wk36

#print axioms Erdos634.Draft.Wk36.tile_sas
#print axioms Erdos634.Draft.Wk36.angle_unique
#print axioms Erdos634.Draft.Wk36.rat_pos_ratio
#print axioms Erdos634.Draft.Wk36.common_unit
