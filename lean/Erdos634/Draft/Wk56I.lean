import Erdos634.Draft.Wk56H

/-!
# Wk56I: the area of the regular octagon, `vol (regPoly 8 ρ) = ρ² · 8 (√2 - 1)`, from its three slabs

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) 411-425 (R_8).
-/

namespace Erdos634.Draft.Wk56

open Erdos634.Geometry Erdos634.Draft.Wk38 MeasureTheory
open scoped RealInnerProductSpace Pointwise ENNReal

theorem volume_regPoly8 {ρ : ℝ} (hρ : 0 < ρ) :
    volume (regPoly 8 ρ) = ENNReal.ofReal (8 * ρ ^ 2 * (Real.sqrt 2 - 1)) := by
  have hs := sq2
  have hp := sq2_pos
  have hs1 : 1 < Real.sqrt 2 := by nlinarith
  have hs2 : Real.sqrt 2 < 2 := by nlinarith
  obtain ⟨fa, fb, fc, fd, fe⟩ := frame_e
  set s := Real.sqrt 2
  have hy0 : 0 < ρ * (s - 1) := by nlinarith
  have hH : 0 < ρ * (2 - s) := by nlinarith
  have hHB : ρ * (2 - s) ≤ 2 * ρ := by nlinarith
  -- convexity, closedness
  have cMid : Convex ℝ (oMid ρ) := frImg_convex fa fb fd (trapCoords_convex _ _ _)
  have cTop : Convex ℝ (oTop ρ) := frImg_convex fa fb fd (trapCoords_convex _ _ _)
  have cBot : Convex ℝ (oBot ρ) := frImg_convex fa fc fe (trapCoords_convex _ _ _)
  have kMid : IsClosed (oMid ρ) := frImg_closed _ _ _ (trapCoords_compact (le_refl _) (by linarith))
  have kTop : IsClosed (oTop ρ) := frImg_closed _ _ _ (trapCoords_compact zero_le_one hH.le)
  have kBot : IsClosed (oBot ρ) := frImg_closed _ _ _ (trapCoords_compact zero_le_one hH.le)
  have hm : (pt 0 1 : Plane) ≠ 0 := by
    intro h; have := congrArg (fun w : Plane => w 1) h; simp at this
  have dMT : Disjoint (interior (oMid ρ)) (interior (oTop ρ)) := by
    refine disjoint_interior_of_halfplanes (m := pt 0 1) hm (r := ρ * (s - 1)) ?_ ?_
    · intro z hz
      have := (oMid_iff ρ z).mp hz
      simp only [Set.mem_setOf_eq, inner_eq, pt_zero, pt_one]; linarith [this.2.2.2]
    · intro z hz
      have := (oTop_iff ρ z).mp hz
      simp only [Set.mem_setOf_eq, inner_eq, pt_zero, pt_one]; linarith [this.1]
  have dBM : Disjoint (interior (oBot ρ)) (interior (oMid ρ)) := by
    refine disjoint_interior_of_halfplanes (m := pt 0 1) hm (r := -(ρ * (s - 1))) ?_ ?_
    · intro z hz
      have := (oBot_iff ρ z).mp hz
      simp only [Set.mem_setOf_eq, inner_eq, pt_zero, pt_one]; linarith [this.2.1]
    · intro z hz
      have := (oMid_iff ρ z).mp hz
      simp only [Set.mem_setOf_eq, inner_eq, pt_zero, pt_one]; linarith [this.2.2.1]
  have dBT : Disjoint (interior (oBot ρ)) (interior (oTop ρ)) := by
    refine disjoint_interior_of_halfplanes (m := pt 0 1) hm (r := 0) ?_ ?_
    · intro z hz
      have := (oBot_iff ρ z).mp hz
      simp only [Set.mem_setOf_eq, inner_eq, pt_zero, pt_one]; linarith [this.2.1]
    · intro z hz
      have := (oTop_iff ρ z).mp hz
      simp only [Set.mem_setOf_eq, inner_eq, pt_zero, pt_one]; linarith [this.1]
  rw [← regPoly8_eq_slabs hρ]
  rw [volume_iUnion_sum (P := ![oMid ρ, oTop ρ, oBot ρ]) ?_ ?_ ?_]
  · rw [Fin.sum_univ_three]
    show volume (oMid ρ) + volume (oTop ρ) + volume (oBot ρ) = _
    have v1 : volume (oMid ρ) = ENNReal.ofReal (2 * (ρ * (s - 1)) * (2 * ρ - 2 * (ρ * (s - 1)) * 0)) :=
      volume_frImg_trap fa fb fd (le_refl _) (by linarith) (by nlinarith)
    have v2 : volume (oTop ρ) = ENNReal.ofReal (ρ * (2 - s) * (2 * ρ - ρ * (2 - s) * 1)) :=
      volume_frImg_trap fa fb fd zero_le_one hH.le (by nlinarith)
    have v3 : volume (oBot ρ) = ENNReal.ofReal (ρ * (2 - s) * (2 * ρ - ρ * (2 - s) * 1)) :=
      volume_frImg_trap fa fc fe zero_le_one hH.le (by nlinarith)
    rw [v1, v2, v3, ← ENNReal.ofReal_add (by nlinarith) (by nlinarith), ← ENNReal.ofReal_add (by nlinarith) (by nlinarith)]
    congr 1
    nlinarith
  · intro i; fin_cases i
    · exact cMid
    · exact cTop
    · exact cBot
  · intro i; fin_cases i
    · exact kMid
    · exact kTop
    · exact kBot
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact dMT
    · exact dBM.symm
    · exact dMT.symm
    · exact absurd rfl hij
    · exact dBT.symm
    · exact dBM
    · exact dBT
    · exact absurd rfl hij

end Erdos634.Draft.Wk56
