import Mathlib
import Erdos634.Draft.LaczFormal4e
import Erdos634.Draft.BeesonOther633C
import Erdos634.TilePlacement
import Mathlib
import Erdos634.Draft.BRPFF
import Erdos634.Draft.BeesonOther633F

/-!
# W1L4b: non-vacuity witness for the unrestricted Theorem 9 (`W1Thm9`): the kernel-checked 143-tiling

NOTE, UNAUDITED.  Credit: Beeson-Laczkovich-Zhang (the construction of this witness is that of `BeesonOther633F.thm11_witness`), Laczkovich, Beeson-Rosu, Bonfioli.
A REAL `CongruentDissection 143` (tile (3,5,7), scalene target (39,49,55)) with `not IsoT` and an angle not a rational multiple of `pi`; with `W1L3.w1_thm9` its conclusion is a disjunction
of which the first alternative (reptile) fails and the others are the Group 1 / Group 2 shapes (the 143-tiling is neither, so this is a *control* that the hypotheses are satisfiable; the theorem then says the tiling
must be one of the listed shapes or a reptile, and it is by `thm11` of Beeson-Laczkovich-Zhang on the same data).
-/
open scoped Classical
open Real Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.RG Erdos634.Draft.G3CAng Erdos634.Draft.TheoremPConditional Erdos634.Draft.LaczFormal4 Erdos634.Draft.BeesonOther633B Erdos634.Draft.BeesonOther633C
open Erdos634.Draft.BRPFF

namespace Erdos634.Draft.W1L4b

theorem w1_thm9_witness : ∃ D : CongruentDissection 143, ¬ IsoT D ∧ ∃ k, IrrPi (D.model.angleAt k) := by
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
  refine ⟨D, ?_, σ 0, α_irr⟩
  rintro ⟨i, j, hij, h⟩
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp at h; linarith)

end Erdos634.Draft.W1L4b

#print axioms Erdos634.Draft.W1L4b.w1_thm9_witness
