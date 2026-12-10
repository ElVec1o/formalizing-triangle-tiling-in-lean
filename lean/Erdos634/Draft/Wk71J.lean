import Mathlib
import Erdos634.Draft.Wk71I
import Erdos634.Draft.Wk69J

/-!
# Wk71J: DCG 48 (2012), Theorem 2.1 existence (ii), (iii), `gamma != pi/2`, WITH the regularity clause (item 15e, atom G8a)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, p. 334-335: existence discussion (ii), (iii): "...A can be decomposed into finitely many nonoverlapping rational symmetric trapezoids of angles
`delta` and `pi - delta` ... each of these symmetric trapezoids can be tiled with congruent copies of a triangle of angles alpha, beta, gamma [Lemma 2.2 of DM 140] ... by Lemma 2.1 ... A itself can be tiled ...
It is easy to check that the tiling obtained this way is regular."), Beeson, Beeson-Zhang; `Wk69.exist_ii_noreg`, `exist_iii_noreg` (the tiling without the regularity clause).

`exist_ii_reg`, `exist_iii_reg`: the hypotheses of `Wk69.exist_ii_noreg`, `exist_iii_noreg` (`alpha, beta, gamma > 0`, `alpha + beta + gamma = pi`, `sin alpha`, `sin beta` commensurable with `sin gamma`, `gamma != pi/2`,
`P : ConvPoly M` rational with `M - 2` angles `gamma` (ii) resp. `alpha + beta` (iii) and the two others integer multiples of `alpha + beta` resp. `gamma`) give a `PolyTiling` of `P` by congruent triangles that is REGULAR
(`RegularPQ`, the print's first alternative `p_i = q_i`: at every vertex the number of angles `alpha` equals the number of angles `beta`) with shape `{alpha, beta, gamma}` and with the model angles
`alpha, beta, gamma` at the model vertices `0, 1, 2`.
Mechanism: the decomposition into rational isosceles trapezoids (`Wk68.cond3_trapDecR`), each a `CLD` of zero defect (`Wk71H.ratTrap_CLD`, whose core is `trap_iii_LD`: the defects `[C] - [E]` of the triangle `EBC` and
`[E] - [C]` of the trapezoid `AECD` cancel inside one trapezoid), the union and the scaling (`Wk71I.trapDecR_regular`).
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.Laczkovich9z6 Erdos634.Draft.Wk68 Erdos634.Draft.Wk69
  Erdos634.LaczL22 Erdos634.LaczL35 Erdos634.Draft.Wk71
open scoped Classical

namespace Erdos634.Draft.Wk71

theorem shape_of_model_angles {N : ℕ} (C : CongruentRegionDissection N) {α β γ : ℝ} (h0 : angleAt C.model 0 = α)
    (h1 : angleAt C.model 1 = β) (h2 : angleAt C.model 2 = γ) : shape C = ({α, β, γ} : Multiset ℝ) := by
  unfold shape
  rw [h0, h1, h2]
  simp only [Multiset.insert_eq_cons]
  rw [Multiset.cons_swap]
  congr 1
  exact Multiset.cons_swap _ _ _

/-- the common core: a rational trapezoid decomposition with `delta = gamma` and a rational triangle with `gamma` at vertex `1` give a regular tiling of the shape `{alpha, beta, gamma}` -/
theorem exist_core_reg {M : ℕ} [NeZero M] (P : ConvPoly M) (R : RTri) {α β γ : ℝ} (h0 : vang R.Δ 0 = α) (h1 : vang R.Δ 1 = γ)
    (h2 : vang R.Δ 2 = β) (hγ0 : 0 < γ) (hγ1 : γ < Real.pi) {u0 : ℝ} (hu0 : 0 < u0) {k : ℕ}
    (hdec : TrapDecR u0 (Real.pi - γ) γ P.carrier k) :
    ∃ (N : ℕ) (T : PolyTiling N M), T.P = P ∧ RegularPQ T.C ∧ shape T.C = ({α, β, γ} : Multiset ℝ) ∧
      angleAt T.C.model 0 = α ∧ angleAt T.C.model 1 = β ∧ angleAt T.C.model 2 = γ := by
  obtain ⟨N, T, hT, hreg, a0, a1, a2⟩ := trapDecR_regular P R h1 hγ0 hγ1 hu0 hdec
  rw [h0] at a0
  rw [h2] at a1
  rw [h1] at a2
  exact ⟨N, T, hT, hreg, shape_of_model_angles T.C a0 a1 a2, a0, a1, a2⟩

/-- **Theorem 2.1 existence (ii), `gamma != pi/2`, regular.** -/
theorem exist_ii_reg {M : ℕ} [NeZero M] (P : ConvPoly M) {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hs : α + β + γ = Real.pi)
    (h1 : Comm (Real.sin α) (Real.sin γ)) (h2 : Comm (Real.sin β) (Real.sin γ)) (hγ2 : γ ≠ Real.pi / 2)
    (hrat : RationalPoly P) (i j : Fin M) (hij : i ≠ j) (hang : ∀ k, k ≠ i → k ≠ j → P.angle k = γ) (m n : ℕ)
    (hi : P.angle i = m * (α + β)) (hj : P.angle j = n * (α + β)) :
    ∃ (N : ℕ) (T : PolyTiling N M), T.P = P ∧ RegularPQ T.C ∧ shape T.C = ({α, β, γ} : Multiset ℝ) ∧
      angleAt T.C.model 0 = α ∧ angleAt T.C.model 1 = β ∧ angleAt T.C.model 2 = γ := by
  obtain ⟨R, r0, r1, r2⟩ := exists_RTri_angles hα hβ hγ hs h1 h2
  have hpg : Real.pi - γ = α + β := by linarith
  have hcos : Real.cos γ = (R.cos1 : ℝ) := by rw [← r1]; exact cos_vang1_cos1 R
  obtain ⟨u0, hu0, k, hdec⟩ := cond3_trapDecR P hrat hcos hγ2 i j hij hang m n (by rw [hpg]; exact hi) (by rw [hpg]; exact hj)
  exact exist_core_reg P R r0 r1 r2 hγ (by linarith) hu0 hdec

/-- **Theorem 2.1 existence (iii), `gamma != pi/2`, regular.** -/
theorem exist_iii_reg {M : ℕ} [NeZero M] (P : ConvPoly M) {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hs : α + β + γ = Real.pi)
    (h1 : Comm (Real.sin α) (Real.sin γ)) (h2 : Comm (Real.sin β) (Real.sin γ)) (hγ2 : γ ≠ Real.pi / 2)
    (hrat : RationalPoly P) (i j : Fin M) (hij : i ≠ j) (hang : ∀ k, k ≠ i → k ≠ j → P.angle k = α + β) (m n : ℕ)
    (hi : P.angle i = m * γ) (hj : P.angle j = n * γ) :
    ∃ (N : ℕ) (T : PolyTiling N M), T.P = P ∧ RegularPQ T.C ∧ shape T.C = ({α, β, γ} : Multiset ℝ) ∧
      angleAt T.C.model 0 = α ∧ angleAt T.C.model 1 = β ∧ angleAt T.C.model 2 = γ := by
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
  exact exist_core_reg P R r0 r1 r2 hγ (by linarith) hu0 hdec'

#print axioms Erdos634.Draft.Wk71.exist_ii_reg
#print axioms Erdos634.Draft.Wk71.exist_iii_reg

end Erdos634.Draft.Wk71
