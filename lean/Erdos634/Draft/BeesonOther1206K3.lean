import Mathlib
import Erdos634.Draft.BeesonOther1206K2
import Erdos634.Draft.FDC63
import Erdos634.Draft.RWSquarefree
import Erdos634.Draft.LaczFormalBase
import Erdos634.BADFinal
import Erdos634.Draft.LaczFormal2B7A

/-!
# Witness for the `d`-matrix equation (18): the 63-tiling

NOTE, UNAUDITED.  Credit: Beeson (the tile `(2,3,4)` and the 63-tiling, `thm:63` in Beeson-Rosu / our `FDC63`), Laczkovich, Zhang, Herdt, Rosu, Paliy.
The real 63-tiling (target `(21,24,18)`, tile `(2,3,4)`), suitably labelled, satisfies every hypothesis of `tt2_dmat18`:
`cos alpha = 7/8`, `cos beta = 11/16`, `cos gamma = -1/4`, target angles `2 alpha, beta, alpha + beta` at vertices `0, 1, 2`.
Here `sin(alpha/2) = 1/4` is rational, so this is NOT a witness for Lemmas 12 and 14-19 (hypothesis `sin(alpha/2)` irrational); it is a witness for (18).
-/

open scoped Classical

namespace Erdos634.Draft.BeesonOther1206K3

open Erdos634.Geometry Erdos634.BeesonMap22a

theorem ang_bounds (T : Tri) (k : Fin 3) : 0 ≤ T.angleAt k ∧ T.angleAt k ≤ Real.pi := by
  unfold Tri.angleAt cornerAngle
  exact ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩

theorem inj_cos {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ Real.pi) (hy : 0 ≤ y ∧ y ≤ Real.pi) (h : Real.cos x = Real.cos y) : x = y :=
  Real.injOn_cos ⟨hx.1, hx.2⟩ ⟨hy.1, hy.2⟩ h

theorem dmat18_witness_63 :
    ∃ D : CongruentDissection 63, ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ 3 * α + 2 * β = Real.pi ∧
      D.model.angleAt 0 = α ∧ D.model.angleAt 1 = β ∧ D.model.angleAt 2 = Real.pi - α - β ∧
      D.target.angleAt 0 = 2 * α ∧ D.target.angleAt 1 = β ∧ D.target.angleAt 2 = α + β ∧
      dist (D.model.pts 1) (D.model.pts 2) < dist (D.model.pts 0) (D.model.pts 2) ∧
      dist (D.model.pts 0) (D.model.pts 2) < dist (D.model.pts 0) (D.model.pts 1) := by
  obtain ⟨D0, ⟨τt, t1, t2, t3⟩, ⟨τm, m1, m2, m3⟩⟩ := Erdos634.Draft.FDC63.thm63_paper
  set ρ : Equiv.Perm (Fin 3) := (Equiv.swap (1 : Fin 3) 2).trans τt with hρ
  have s0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  have s1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
  have s2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
  have r0 : ρ 0 = τt 0 := by simp [hρ, s0]
  have r1 : ρ 1 = τt 2 := by simp [hρ, s1]
  have r2 : ρ 2 = τt 1 := by simp [hρ, s2]
  let D : CongruentDissection 63 := (Erdos634.BADL2.relabelCD D0 ρ).relabelModel τm
  have hT : ∀ k, D.target.pts k = D0.target.pts (ρ k) := fun k => rfl
  have hM : ∀ k, D.model.pts k = D0.model.pts (τm k) := fun k => rfl
  have q0 : D.target.oppLen 0 = 21 := by
    show dist (D.target.pts 1) (D.target.pts 2) = 21
    rw [hT, hT, r1, r2, dist_comm]; exact t1
  have q1 : D.target.oppLen 1 = 18 := by
    show dist (D.target.pts 2) (D.target.pts 0) = 18
    rw [hT, hT, r2, r0, dist_comm]; exact t3
  have q2 : D.target.oppLen 2 = 24 := by
    show dist (D.target.pts 0) (D.target.pts 1) = 24
    rw [hT, hT, r0, r1, dist_comm]; exact t2
  have o0 : D.model.oppLen 0 = 2 := by
    show dist (D.model.pts 1) (D.model.pts 2) = 2
    rw [hM, hM]; exact m1
  have o1 : D.model.oppLen 1 = 3 := by
    show dist (D.model.pts 2) (D.model.pts 0) = 3
    rw [hM, hM]; exact m2
  have o2 : D.model.oppLen 2 = 4 := by
    show dist (D.model.pts 0) (D.model.pts 1) = 4
    rw [hM, hM]; exact m3
  have e10 : (1 : Fin 3) + 1 = 2 := rfl
  have e12 : (1 : Fin 3) + 2 = 0 := rfl
  have e20 : (2 : Fin 3) + 1 = 0 := rfl
  have e22 : (2 : Fin 3) + 2 = 1 := rfl
  have e00 : (0 : Fin 3) + 1 = 1 := rfl
  have e02 : (0 : Fin 3) + 2 = 2 := rfl
  have cm0 := Erdos634.Draft.RWSquarefree.cos_angleAt_mul D.model 0
  have cm1 := Erdos634.Draft.RWSquarefree.cos_angleAt_mul D.model 1
  have cm2 := Erdos634.Draft.RWSquarefree.cos_angleAt_mul D.model 2
  have ct0 := Erdos634.Draft.RWSquarefree.cos_angleAt_mul D.target 0
  have ct1 := Erdos634.Draft.RWSquarefree.cos_angleAt_mul D.target 1
  have ct2 := Erdos634.Draft.RWSquarefree.cos_angleAt_mul D.target 2
  rw [e00, e02, o1, o2, o0] at cm0
  rw [e10, e12, o2, o0, o1] at cm1
  rw [e20, e22, o0, o1, o2] at cm2
  rw [e00, e02, q1, q2, q0] at ct0
  rw [e10, e12, q2, q0, q1] at ct1
  rw [e20, e22, q0, q1, q2] at ct2
  norm_num at cm0 cm1 cm2 ct0 ct1 ct2
  have ca : Real.cos (D.model.angleAt 0) = 7 / 8 := by linarith
  have cb : Real.cos (D.model.angleAt 1) = 11 / 16 := by linarith
  have cg : Real.cos (D.model.angleAt 2) = -1 / 4 := by linarith
  have cT0 : Real.cos (D.target.angleAt 0) = 17 / 32 := by linarith
  have cT1 : Real.cos (D.target.angleAt 1) = 11 / 16 := by linarith
  have cT2 : Real.cos (D.target.angleAt 2) = 1 / 4 := by linarith
  have hsum := Erdos634.Draft.LaczFormal.angleAt_sum D.model
  have hsumT := Erdos634.Draft.LaczFormal.angleAt_sum D.target
  set α := D.model.angleAt 0 with hα
  set β := D.model.angleAt 1 with hβ
  have hγ : D.model.angleAt 2 = Real.pi - α - β := by linarith
  have hα2 : α ≤ Real.pi / 2 := by
    by_contra hn
    have := Real.cos_neg_of_pi_div_two_lt_of_lt (not_le.1 hn) (by linarith [(ang_bounds D.model 0).2, Real.pi_pos])
    linarith
  have hA0 : D.target.angleAt 0 = 2 * α := by
    apply inj_cos (ang_bounds _ _)
    · exact ⟨by linarith [(ang_bounds D.model 0).1], by linarith⟩
    · rw [Real.cos_two_mul, ca, cT0]; norm_num
  have hA1 : D.target.angleAt 1 = β := by
    apply inj_cos (ang_bounds _ _) (ang_bounds _ _); rw [cT1, cb]
  have hA2 : D.target.angleAt 2 = α + β := by
    apply inj_cos (ang_bounds _ _)
    · exact ⟨by linarith [(ang_bounds D.model 0).1, (ang_bounds D.model 1).1],
        by linarith [(ang_bounds D.model 2).1]⟩
    · rw [show α + β = Real.pi - D.model.angleAt 2 by linarith, Real.cos_pi_sub, cg, cT2]; norm_num
  refine ⟨D, α, β, ?_, ?_, ?_, rfl, rfl, hγ, hA0, hA1, hA2, ?_, ?_⟩
  · exact Erdos634.Laczkovich.L2B7A.angleAt_pos' D.model 0
  · exact Erdos634.Laczkovich.L2B7A.angleAt_pos' D.model 1
  · linarith
  · have : dist (D.model.pts 1) (D.model.pts 2) = 2 := o0
    have h2 : dist (D.model.pts 0) (D.model.pts 2) = 3 := by rw [dist_comm]; exact o1
    rw [this, h2]; norm_num
  · have h2 : dist (D.model.pts 0) (D.model.pts 2) = 3 := by rw [dist_comm]; exact o1
    have h3 : dist (D.model.pts 0) (D.model.pts 1) = 4 := o2
    rw [h2, h3]; norm_num

#print axioms dmat18_witness_63

/-- Non-vacuity of `tt2_dmat18`: on the 63-tiling it yields the `d` matrix. -/
theorem tt2_dmat18_on_63 :
    ∃ D : CongruentDissection 63, ∃ (p d e g m f h' l r : ℕ) (lam : ℝ), 0 < lam ∧ 1 ≤ e ∧ 1 ≤ f ∧ 1 ≤ r ∧
      dist (D.target.pts 1) (D.target.pts 2) = lam * dist (D.model.pts 1) (D.model.pts 2) * (2 * Real.cos (D.model.angleAt 0)) := by
  obtain ⟨D, α, β, hα, hβ, h, h0, h1, h2, t0, t1, t2, hab, hbc⟩ := dmat18_witness_63
  obtain ⟨p, d, e, g, m, f, h', l, r, lam, hl, he, hf, hr, -, -, -, hX, -, -⟩ :=
    Erdos634.Draft.BeesonOther1206K2.tt2_dmat18 (by norm_num) D α β hα hβ h h0 h1 h2 t0 t1 t2 hab hbc
  exact ⟨D, p, d, e, g, m, f, h', l, r, lam, hl, he, hf, hr, by rw [h0, hX]; ring⟩

#print axioms tt2_dmat18_on_63

end Erdos634.Draft.BeesonOther1206K3
