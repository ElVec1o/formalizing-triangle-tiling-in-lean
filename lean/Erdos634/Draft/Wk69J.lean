import Mathlib
import Erdos634.Draft.Wk69H
import Erdos634.Draft.Wk69I
import Erdos634.Draft.Wk68J

/-!
# Wk69J: DCG 48 (2012), Theorem 2.1 existence (ii), (iii): the tiling WITHOUT regularity (item 15c, atom R11b)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, p. 334-335: existence discussion (ii), (iii); Discrete Math. 140 (1995) Lemmas 2.1, 2.2; DCG 19 (1998) Lemma 8), Beeson, Beeson-Zhang.

PRINTED (p. 334): "(ii)/(iii) ... Then `cos gamma` is rational ... putting `delta = gamma` if `A` satisfies (ii) and `delta = alpha + beta` if `A` satisfies (iii), `A` is rational, `cos delta` is rational,
`N - 2` angles of `A` equal `delta`, and the other two angles are integer multiples of `pi - delta`.  `A` can be decomposed into finitely many nonoverlapping rational symmetric trapezoids of angles `delta`, `pi - delta`.
By Lemma 2.2 of [2] each is tiled with congruent copies of a triangle of angles `alpha, beta, gamma`; by Lemma 2.1, `A` is tiled with congruent copies.  It is easy to check that the tiling is regular."

LEAN.  The REGULARITY clause is NOT proved here (atom R11d, open).  `exist_ii_noreg`, `exist_iii_noreg`: for `alpha, beta, gamma > 0`, `alpha + beta + gamma = pi`, `sin alpha`, `sin beta` commensurable with `sin gamma`
(so the three sines are pairwise commensurable), `gamma != pi/2`, and a convex `P : ConvPoly M` that is rational with `M - 2` angles `gamma` (ii) resp. `alpha + beta` (iii) and the other two integer multiples of
`alpha + beta` resp. `gamma`, there is a tiling `T : PolyTiling N M` of `P` by congruent triangles whose three angles are exactly `{alpha, beta, gamma}`.
The case `gamma = pi/2` (a rectangle) is the open atom R11c.
-/

namespace Erdos634.Draft.Wk69

open scoped Classical
open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.Laczkovich9z6 Erdos634.Draft.Wk68 Erdos634.LaczL22 Erdos634.LaczL35 Erdos634.TilePlacement

theorem shapeOf_of_angles (R : RTri) {α β γ : ℝ} (h0 : vang R.Δ 0 = α) (h1 : vang R.Δ 1 = γ) (h2 : vang R.Δ 2 = β) :
    shapeOf R.Δ = ({α, β, γ} : Multiset ℝ) := by
  have e0 : angleAt R.Δ 0 = vang R.Δ 0 := rfl
  have e1 : angleAt R.Δ 1 = vang R.Δ 1 := rfl
  have e2 : angleAt R.Δ 2 = vang R.Δ 2 := rfl
  unfold shapeOf
  rw [e0, e1, e2, h0, h1, h2]
  simp only [Multiset.insert_eq_cons]
  exact Multiset.cons_swap _ _ _

/-- the common core: a rational trapezoid decomposition with `delta' = gamma` and a rational triangle with `gamma` at vertex 1 give a tiling with the triangle's shape -/
theorem exist_core {M : ℕ} [NeZero M] (P : ConvPoly M) (R : RTri) {α β γ : ℝ} (h0 : vang R.Δ 0 = α) (h1 : vang R.Δ 1 = γ)
    (h2 : vang R.Δ 2 = β) (hγ0 : 0 < γ) (hγ1 : γ < Real.pi) {u0 : ℝ} (hu0 : 0 < u0) {k : ℕ}
    (hdec : TrapDecR u0 (Real.pi - γ) γ P.carrier k) : ∃ (N : ℕ) (T : PolyTiling N M), T.P = P ∧ shape T.C = ({α, β, γ} : Multiset ℝ) := by
  obtain ⟨N, T, hT, hs⟩ := trapDecR_spec_mem P R h1 hγ0 hγ1 hu0 hdec
  exact ⟨N, T, hT, by rw [← hs]; exact shapeOf_of_angles R h0 h1 h2⟩

/-- **Thm 2.1 existence (ii), tiling part:** `A` rational, `M - 2` angles `gamma`, the other two multiples of `alpha + beta`, sines commensurable, `gamma != pi/2`. -/
theorem exist_ii_noreg {M : ℕ} [NeZero M] (P : ConvPoly M) {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hs : α + β + γ = Real.pi)
    (h1 : Comm (Real.sin α) (Real.sin γ)) (h2 : Comm (Real.sin β) (Real.sin γ)) (hγ2 : γ ≠ Real.pi / 2)
    (hrat : RationalPoly P) (i j : Fin M) (hij : i ≠ j) (hang : ∀ k, k ≠ i → k ≠ j → P.angle k = γ) (m n : ℕ)
    (hi : P.angle i = m * (α + β)) (hj : P.angle j = n * (α + β)) :
    ∃ (N : ℕ) (T : PolyTiling N M), T.P = P ∧ shape T.C = ({α, β, γ} : Multiset ℝ) := by
  obtain ⟨R, r0, r1, r2⟩ := exists_RTri_angles hα hβ hγ hs h1 h2
  have hpg : Real.pi - γ = α + β := by linarith
  have hcos : Real.cos γ = (R.cos1 : ℝ) := by rw [← r1]; exact cos_vang1_cos1 R
  obtain ⟨u0, hu0, k, hdec⟩ := cond3_trapDecR P hrat hcos hγ2 i j hij hang m n (by rw [hpg]; exact hi) (by rw [hpg]; exact hj)
  exact exist_core P R r0 r1 r2 hγ (by linarith) hu0 hdec

/-- **Thm 2.1 existence (iii), tiling part:** `M - 2` angles `alpha + beta`, the other two multiples of `gamma`. -/
theorem exist_iii_noreg {M : ℕ} [NeZero M] (P : ConvPoly M) {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hs : α + β + γ = Real.pi)
    (h1 : Comm (Real.sin α) (Real.sin γ)) (h2 : Comm (Real.sin β) (Real.sin γ)) (hγ2 : γ ≠ Real.pi / 2)
    (hrat : RationalPoly P) (i j : Fin M) (hij : i ≠ j) (hang : ∀ k, k ≠ i → k ≠ j → P.angle k = α + β) (m n : ℕ)
    (hi : P.angle i = m * γ) (hj : P.angle j = n * γ) :
    ∃ (N : ℕ) (T : PolyTiling N M), T.P = P ∧ shape T.C = ({α, β, γ} : Multiset ℝ) := by
  obtain ⟨R, r0, r1, r2⟩ := exists_RTri_angles hα hβ hγ hs h1 h2
  have hpg : Real.pi - (α + β) = γ := by linarith
  have hcos : Real.cos (α + β) = ((-R.cos1 : ℚ) : ℝ) := by
    have : α + β = Real.pi - γ := by linarith
    rw [this, Real.cos_pi_sub, ← r1, cos_vang1_cos1]; push_cast; ring
  have hne : α + β ≠ Real.pi / 2 := by
    intro h; apply hγ2; linarith
  obtain ⟨u0, hu0, k, hdec⟩ := cond3_trapDecR P hrat hcos hne i j hij hang m n (by rw [hpg]; exact hi) (by rw [hpg]; exact hj)
  have hdec' : TrapDecR u0 (Real.pi - γ) γ P.carrier k := by
    have hsw := TrapDecR_swap hdec
    have e : Real.pi - γ = α + β := by linarith
    rw [hpg] at hsw
    rw [e]
    exact hsw
  exact exist_core P R r0 r1 r2 hγ (by linarith) hu0 hdec'

/-- witness (ii): the regular hexagon, `gamma = 2 pi/3`... needs `sin` commensurable: not satisfiable with `alpha + beta = pi/3` and rational sines in general; instead the (ii) hypotheses
are checked on the hexagon with the data of `Wk69H.hexC_cond3` through the (iii)-shape `delta = 2 pi/3 = alpha + beta`, `gamma = pi/3`: see `exist_iii_hexagon_data` -/
theorem exist_iii_hexagon_data : Cond3 Erdos634.Draft.Wk53.hexC := hexC_cond3

#print axioms Erdos634.Draft.Wk69.exist_ii_noreg
#print axioms Erdos634.Draft.Wk69.exist_iii_noreg

end Erdos634.Draft.Wk69
