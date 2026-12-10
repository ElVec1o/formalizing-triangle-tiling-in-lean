import Mathlib
import Erdos634.Draft.Wk23ConvexAngleBridge2

/-!
# Witnesses for `Wk23ConvexAngleBridge2.orientation_sign` (both signs) on the dart

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Lemma 3), Beeson-Zhang.

The dart `Zd` of `Wk23Lemma3NCWit` (vertices `A(0,0), B(1,3), C(3,0), R(2,1)`) is traversed counter-clockwise as `A → R → C → B → A`.
* `peak_oriented`: at `B` with outgoing edge toward `A` (`u = A - B`) and `w = C - B`: the left collar `LeftCollar Zd B u` is proved, `0 < crs u w`, and `Zd` is locally the wedge.
* `reflex_oriented`: at `R` with outgoing edge toward `C` (`u = C - R`) and `w = A - R`: the left collar is proved, `crs u w < 0`, and `Zd` is locally the reflex sector.
So every hypothesis of `orientation_sign` is satisfied, with both outcomes.
-/

namespace Erdos634.Draft.Wk23ConvexAngleBridge2Wit

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Laczkovich.L1990Loc
open Erdos634.Laczkovich.L1990NC2 (seg_coords)
open Erdos634.Draft.Wk23ConvexAngleBridge Erdos634.Draft.Wk23ConvexAngleBridgeWit Erdos634.Draft.Wk23Lemma3NCWit
open Erdos634.Draft.Wk23ConvexAngleBridge2

theorem peak_oriented :
    ∃ ε : ℝ, 0 < ε ∧ Zd ∩ Metric.ball (Pd 1) ε = Wc (Pd 1) (Pd 0 - Pd 1) (Qd 1 - Pd 1) ∩ Metric.ball (Pd 1) ε ∧
      0 < crs (Pd 0 - Pd 1) (Qd 1 - Pd 1) ∧ LeftCollar Zd (Pd 1) (Pd 0 - Pd 1) := by
  have hc : crs (Pd 0 - Pd 1) (Qd 1 - Pd 1) ≠ 0 := by
    simp [crs, Pd, Qd, mkPt_zero, mkPt_one]; norm_num
  have hpos : 0 < crs (Pd 0 - Pd 1) (Qd 1 - Pd 1) := by
    simp [crs, Pd, Qd, mkPt_zero, mkPt_one]; norm_num
  obtain ⟨ε, hε, hfr0⟩ := hfr_of_edgeData edgeData_Zd (i1 := 1) (i2 := 0) (V := Pd 1) rfl (by simp [Pd, Qd])
    (by
      intro k hk1 hk2 hseg
      obtain ⟨s, hs0, hs1, e0, e1⟩ := seg_coords hseg
      fin_cases k <;> simp [Pd, Qd, mkPt_zero, mkPt_one] at e0 e1 hk1 hk2 <;> linarith)
  have hfr : frontier Zd ∩ Metric.ball (Pd 1) ε =
      (Ray (Pd 1) (Pd 0 - Pd 1) ∪ Ray (Pd 1) (Qd 1 - Pd 1)) ∩ Metric.ball (Pd 1) ε := by
    rw [hfr0, Set.union_comm]
  have hreg : Pd 1 ∈ closure (interior Zd) := by
    refine mem_closure_of_dir (mkPt 0 (-1)) (a := 1) (by norm_num) ?_
    intro t ht0 ht1
    refine interior_of_open isOpen_OW OW_sub ?_
    simp only [Pd, OW, Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one]
    simp [Matrix.cons_val_zero, mkPt_zero, mkPt_one]
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hcol : LeftCollar Zd (Pd 1) (Pd 0 - Pd 1) := by
    refine ⟨1 / 8, by norm_num, fun t ht0 ht1 => ⟨t, ht0, fun s hs0 hs1 => OW_sub ?_⟩⟩
    simp only [OW, Set.mem_setOf_eq, rot, Pd, Qd, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, mkPt_zero, mkPt_one]
    simp [Matrix.cons_val_zero, mkPt_zero, mkPt_one]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have key := (orientation_sign isClosed_Zd hc hε hfr hreg hcol).1
  exact ⟨ε, hε, key.1 hpos, hpos, hcol⟩

theorem reflex_oriented :
    ∃ ε : ℝ, 0 < ε ∧ Zd ∩ Metric.ball (Pd 3) ε = Rcl (Pd 3) (Pd 2 - Pd 3) (Pd 0 - Pd 3) ∩ Metric.ball (Pd 3) ε ∧
      crs (Pd 2 - Pd 3) (Pd 0 - Pd 3) < 0 ∧ LeftCollar Zd (Pd 3) (Pd 2 - Pd 3) := by
  have hneg : crs (Pd 2 - Pd 3) (Pd 0 - Pd 3) < 0 := by
    simp [crs, Pd, mkPt_zero, mkPt_one]
  have hc : crs (Pd 2 - Pd 3) (Pd 0 - Pd 3) ≠ 0 := hneg.ne
  obtain ⟨ε, hε, hfr0⟩ := hfr_of_edgeData edgeData_Zd (i1 := 3) (i2 := 2) (V := Pd 3) rfl (by simp [Pd, Qd])
    (by
      intro k hk1 hk2 hseg
      obtain ⟨s, hs0, hs1, e0, e1⟩ := seg_coords hseg
      fin_cases k <;> simp [Pd, Qd, mkPt_zero, mkPt_one] at e0 e1 hk1 hk2 <;> linarith)
  have hfr : frontier Zd ∩ Metric.ball (Pd 3) ε =
      (Ray (Pd 3) (Pd 2 - Pd 3) ∪ Ray (Pd 3) (Pd 0 - Pd 3)) ∩ Metric.ball (Pd 3) ε := by
    have h : Qd 3 = Pd 0 := by simp [Pd, Qd]
    have h2 : Pd 2 = Pd 2 := rfl
    rw [hfr0, Set.union_comm, h]
  have hreg : Pd 3 ∈ closure (interior Zd) := by
    refine mem_closure_of_dir (mkPt 0 1) (a := 1 / 2) (by norm_num) ?_
    intro t ht0 ht1
    refine interior_of_open isOpen_OW OW_sub ?_
    simp only [Pd, OW, Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one]
    simp [Matrix.cons_val_zero, mkPt_zero, mkPt_one]
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hcol : LeftCollar Zd (Pd 3) (Pd 2 - Pd 3) := by
    refine ⟨1 / 8, by norm_num, fun t ht0 ht1 => ⟨t, ht0, fun s hs0 hs1 => Or.inr ?_⟩⟩
    simp only [Z2, Set.mem_setOf_eq, rot, Pd, Qd, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, mkPt_zero, mkPt_one]
    simp [Matrix.cons_val_zero, mkPt_zero, mkPt_one]
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  have key := (orientation_sign isClosed_Zd hc hε hfr hreg hcol).2
  exact ⟨ε, hε, key.1 hneg, hneg, hcol⟩

end Erdos634.Draft.Wk23ConvexAngleBridge2Wit

#print axioms Erdos634.Draft.Wk23ConvexAngleBridge2Wit.peak_oriented
#print axioms Erdos634.Draft.Wk23ConvexAngleBridge2Wit.reflex_oriented
