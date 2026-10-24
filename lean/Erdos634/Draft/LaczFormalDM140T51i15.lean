-- Draft/LaczFormalDM140T51i15.lean -- Laczkovich (Discrete Math. 140 (1995)) THEOREM 5.3 (assembled) and non-vacuity witnesses for `thm51_similar`, `thm53_sT_le_four`.
--   `thm53_full`: for `T` with commensurable angles, not equilateral: `s(T) <= 4` (new, `thm53_sT_le_four`) and the `c(T)` clauses of `LaczFormalDM140T53c`
--   (`c(T) <= 2`; `c(T) = 1` if `T` is scalene or the isosceles right triangle; `c(T) = 2` if isosceles, neither right nor equilateral).
--   Witnesses: the one-tile dissection `oneTile T1` of the right isosceles triangle `T1 = tile1` (angles pi/4, pi/2, pi/4): all hypotheses of `thm51_similar` hold (rational model, region = T1),
--   and `T1` satisfies the hypotheses of `thm53_sT_le_four` (rational, a right angle).
-- NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 5.3), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDM140T51i14
import Erdos634.Draft.LaczFormalDM140T51h6
import Erdos634.Draft.LaczFormalDM140T51i5

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.RG Erdos634.TilePlacement
open Erdos634.Draft.LaczFormal.T51i11
open Erdos634.Draft.LaczFormal.T51i14
open Erdos634.Laczkovich9

namespace Erdos634.Draft.LaczFormal.T51i15

theorem thm53_full (T : Tri) (hcomm : Erdos634.Draft.LaczFormal.CommAngles T) (hne : ∃ k, T.angleAt k ≠ Real.pi / 3) :
    (sSet T).Finite ∧ sT T ≤ 4 ∧ (cSet T).Finite ∧ cT T ≤ 2 ∧
    ((∀ i j : Fin 3, i ≠ j → T.angleAt i ≠ T.angleAt j) → cT T = 1) ∧
    ((∃ τ : Equiv.Perm (Fin 3), T.angleAt (τ 0) = Real.pi / 4 ∧ T.angleAt (τ 1) = Real.pi / 4 ∧
      T.angleAt (τ 2) = Real.pi / 2) → cT T = 1) ∧
    (dist (T.pts 2) (T.pts 0) = dist (T.pts 2) (T.pts 1) → T.angleAt 0 ≠ Real.pi / 4 → T.angleAt 0 ≠ Real.pi / 3 → cT T = 2) := by
  have hrat : ∀ k, Rt (T.angleAt k) := (Erdos634.Draft.LaczFormal.commAngles_iff T).mp hcomm
  obtain ⟨hf, hs⟩ := thm53_sT_le_four T hrat hne
  obtain ⟨hcf, hc2⟩ := thm53_cT_le_two T hne hcomm
  exact ⟨hf, hs, hcf, hc2, fun h => (thm53_cT_scalene T hcomm h).2, fun h => (thm53_cT_right_isosceles T hcomm h).2,
    fun hi hr he => (thm53_cT_isosceles T hi hcomm hr he).2⟩

/-- the one-tile dissection of `T1` (angles pi/4, pi/2, pi/4) has a rational model. -/
theorem T1_rat : ∀ k, Rt (Erdos634.Draft.LaczFormal.T51h6.T1.angleAt k) := by
  intro k
  fin_cases k
  · exact ⟨1 / 4, by rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl]; rw [Erdos634.Draft.LaczFormal.RG.tile1_angleAt0]; push_cast; ring⟩
  · exact ⟨1 / 2, by rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl]; rw [Erdos634.Draft.LaczFormal.RG.tile1_angleAt1]; push_cast; ring⟩
  · exact ⟨1 / 4, by rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl]; rw [Erdos634.Draft.LaczFormal.RG.tile1_angleAt2]; push_cast; ring⟩

/-- **Non-vacuity**: `thm51_similar` applies to `oneTile T1`; `thm53_sT_le_four` applies to `T1`. -/
theorem witness_thm51_thm53 :
    (∃ σ ρ : Equiv.Perm (Fin 3), Erdos634.Draft.LaczFormal4.T51d.Out51
      ((Erdos634.Draft.LaczFormal.T51h6.oneTile Erdos634.Draft.LaczFormal.T51h6.T1).model.angleAt (σ 0))
      ((Erdos634.Draft.LaczFormal.T51h6.oneTile Erdos634.Draft.LaczFormal.T51h6.T1).model.angleAt (σ 1))
      ((Erdos634.Draft.LaczFormal.T51h6.oneTile Erdos634.Draft.LaczFormal.T51h6.T1).model.angleAt (σ 2))
      (Erdos634.Draft.LaczFormal.T51h6.T1.angleAt (ρ 0)) (Erdos634.Draft.LaczFormal.T51h6.T1.angleAt (ρ 1))
      (Erdos634.Draft.LaczFormal.T51h6.T1.angleAt (ρ 2))) ∧
    (sSet Erdos634.Draft.LaczFormal.T51h6.T1).Finite ∧ sT Erdos634.Draft.LaczFormal.T51h6.T1 ≤ 4 := by
  refine ⟨Erdos634.Draft.LaczFormal.T51i10.thm51_similar _ _ rfl T1_rat, thm53_sT_le_four _ T1_rat ?_⟩
  refine ⟨1, ?_⟩
  rw [Erdos634.Draft.LaczFormal.RG.tile1_angleAt1]
  have := Real.pi_pos
  intro h; linarith

end Erdos634.Draft.LaczFormal.T51i15

#print axioms Erdos634.Draft.LaczFormal.T51i15.thm53_full
#print axioms Erdos634.Draft.LaczFormal.T51i15.witness_thm51_thm53
