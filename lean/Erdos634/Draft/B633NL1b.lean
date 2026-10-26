import Mathlib
import Erdos634.Draft.LaczFormal4e
import Erdos634.Draft.BeesonOther633C
import Erdos634.TilePlacement
import Mathlib
import Erdos634.Draft.B633NL1
import Erdos634.Draft.BeesonOther633F

/-!
# B633NL1b: non-vacuity witness for `B633NL1.prop13` (Prop 13 of Beeson-Laczkovich-Zhang): the 143-tiling, non-isosceles target and NOT a reptiling

NOTE, UNAUDITED.  Credit: Beeson-Laczkovich-Zhang (Example 6.1: tile (3,5,7), target (39,49,55)); construction of the data as in `BeesonOther633F.thm11_witness`.
`prop13_witness`: a real `CongruentDissection 143` with scalene target, `not SimilarTM D` (sum of sides and sum of squares of sides are incompatible with any similarity ratio), so all hypotheses of `prop13` hold for the
labelling `(A, B, C)` = the target angles in order; `prop13_applied` states the printed table for it.
-/
open scoped Classical
open Real Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.RG Erdos634.Draft.G3CAng Erdos634.Draft.TheoremPConditional Erdos634.Draft.LaczFormal4 Erdos634.Draft.BeesonOther633B Erdos634.Draft.BeesonOther633C
open Erdos634.Draft.TheoremPConditional Erdos634.Draft.B633NL1

namespace Erdos634.Draft.B633NL1b

theorem prop13_witness : ∃ D : CongruentDissection 143, (∀ i j : Fin 3, i ≠ j → D.target.angleAt i ≠ D.target.angleAt j) ∧ ¬ SimilarTM D := by
  obtain ⟨D, t01, t12, t20, m01, m12, m20⟩ := Erdos634.R143TilingBridge.r143_dissection_shape
  have M2 : D.model.oppLen 2 = 14 * 3 :=
    Erdos634.Draft.LaczFormal.BZL7Wit.dist_of_sq (by norm_num) dist_nonneg (by rw [show (14 * 3 : ℝ) ^ 2 = 1764 by norm_num]; exact m01)
  have M0 : D.model.oppLen 0 = 14 * 5 :=
    Erdos634.Draft.LaczFormal.BZL7Wit.dist_of_sq (by norm_num) dist_nonneg (by rw [show (14 * 5 : ℝ) ^ 2 = 4900 by norm_num]; exact m12)
  have M1 : D.model.oppLen 1 = 14 * 7 :=
    Erdos634.Draft.LaczFormal.BZL7Wit.dist_of_sq (by norm_num) dist_nonneg (by rw [show (14 * 7 : ℝ) ^ 2 = 9604 by norm_num]; exact m20)
  set σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2 with hσ
  have σ0 : σ 0 = 2 := by decide
  have σ1 : σ 1 = 0 := by decide
  have σ2 : σ 2 = 1 := by decide
  have o0 : D.model.oppLen (σ 0) = 14 * 3 := by rw [σ0]; exact M2
  have o1 : D.model.oppLen (σ 1) = 14 * 5 := by rw [σ1]; exact M0
  have o2 : D.model.oppLen (σ 2) = 14 * 7 := by rw [σ2]; exact M1
  have cosα : Real.cos (D.model.angleAt (σ 0)) = 13 / 14 := by
    rw [cos_s0 D.model σ (by rw [o1]; norm_num) (by rw [o2]; norm_num), o0, o1, o2]; norm_num
  have α_irr : IrrPi (D.model.angleAt (σ 0)) :=
    irrPi_of_cos _ (13 / 14) (by rw [cosα]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hnot : ¬ ∀ l, ∃ q : ℚ, D.toRegion.model.angleAt l = q * Real.pi := fun h => α_irr (h (σ 0))
  have S0 : dist (D.target.pts 0) (D.target.pts 1) = 14 * 39 :=
    Erdos634.Draft.LaczFormal.BZL7Wit.dist_of_sq (by norm_num) dist_nonneg (by rw [show (14 * 39 : ℝ) ^ 2 = 298116 by norm_num]; exact t01)
  have S1 : dist (D.target.pts 1) (D.target.pts 2) = 14 * 49 :=
    Erdos634.Draft.LaczFormal.BZL7Wit.dist_of_sq (by norm_num) dist_nonneg (by rw [show (14 * 49 : ℝ) ^ 2 = 470596 by norm_num]; exact t12)
  have S2 : dist (D.target.pts 2) (D.target.pts 0) = 14 * 55 :=
    Erdos634.Draft.LaczFormal.BZL7Wit.dist_of_sq (by norm_num) dist_nonneg (by rw [show (14 * 55 : ℝ) ^ 2 = 592900 by norm_num]; exact t20)
  have a01 : D.target.angleAt 0 < D.target.angleAt 1 :=
    Erdos634.TilePlacement.angleAt_lt D.target 0 (by
      show dist (D.target.pts 1) (D.target.pts 2) < dist (D.target.pts 2) (D.target.pts 0)
      rw [S1, S2]; norm_num)
  have a20 : D.target.angleAt 2 < D.target.angleAt 0 :=
    Erdos634.TilePlacement.angleAt_lt D.target 2 (by
      show dist (D.target.pts 0) (D.target.pts 1) < dist (D.target.pts 1) (D.target.pts 2)
      rw [S0, S1]; norm_num)
  have T2 : D.target.oppLen 2 = 14 * 39 := by
    have e : D.target.oppLen 2 = dist (D.target.pts 0) (D.target.pts 1) := rfl
    rw [e, S0]
  have T0 : D.target.oppLen 0 = 14 * 49 := by
    have e : D.target.oppLen 0 = dist (D.target.pts 1) (D.target.pts 2) := rfl
    rw [e, S1]
  have T1 : D.target.oppLen 1 = 14 * 55 := by
    have e : D.target.oppLen 1 = dist (D.target.pts 2) (D.target.pts 0) := rfl
    rw [e, S2]
  refine ⟨D, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (intro h; simp at h; linarith)
  · rintro ⟨μ, τ, h⟩
    have e : ∀ k, D.target.oppLen k = μ * D.model.oppLen (τ k) := fun k => (h k).2
    have s1 : ∑ k, D.target.oppLen k = μ * ∑ k, D.model.oppLen k := by
      calc ∑ k, D.target.oppLen k = ∑ k, μ * D.model.oppLen (τ k) := Finset.sum_congr rfl (fun k _ => e k)
        _ = μ * ∑ k, D.model.oppLen (τ k) := by rw [Finset.mul_sum]
        _ = μ * ∑ k, D.model.oppLen k := by rw [Equiv.sum_comp τ (fun k => D.model.oppLen k)]
    have s2 : ∑ k, D.target.oppLen k ^ 2 = μ ^ 2 * ∑ k, D.model.oppLen k ^ 2 := by
      calc ∑ k, D.target.oppLen k ^ 2 = ∑ k, μ ^ 2 * D.model.oppLen (τ k) ^ 2 :=
            Finset.sum_congr rfl (fun k _ => by rw [e k]; ring)
        _ = μ ^ 2 * ∑ k, D.model.oppLen (τ k) ^ 2 := by rw [Finset.mul_sum]
        _ = μ ^ 2 * ∑ k, D.model.oppLen k ^ 2 := by rw [Equiv.sum_comp τ (fun k => D.model.oppLen k ^ 2)]
    simp only [Fin.sum_univ_three, T0, T1, T2, M0, M1, M2] at s1 s2
    have hμ : μ = 2002 / 210 := by linarith
    rw [hμ] at s2
    norm_num at s2

/-- the printed Prop 13 table holds for the witness, with `(A, B, C)` the target angles in order -/
theorem prop13_applied : ∃ D : CongruentDissection 143, Prop13Concl D (D.target.angleAt 0) (D.target.angleAt 1) (D.target.angleAt 2) := by
  obtain ⟨D, h1, h2⟩ := prop13_witness
  exact ⟨D, prop13 D h1 h2 _ _ _ (List.Perm.refl _)⟩

end Erdos634.Draft.B633NL1b

#print axioms Erdos634.Draft.B633NL1b.prop13_witness
#print axioms Erdos634.Draft.B633NL1b.prop13_applied
