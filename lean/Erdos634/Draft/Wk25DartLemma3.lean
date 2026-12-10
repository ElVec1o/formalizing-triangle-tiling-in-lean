import Mathlib
import Erdos634.Draft.Wk25DartLoop

/-!
# `lemma3_nc_print_angle` and `lemma3_nc_print_ccw` on the dart, at the `SimpleLoop` level

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Lemma 3), Beeson-Zhang.

Every hypothesis of the two theorems of `Wk23ConvexAngleBridge2` is exhibited for the dissection `Dd` of the dart into two triangles and the
counter-clockwise `SimpleLoop` `dartLoop` (vertices `A, R, C, B`) of `Wk25DartLoop`:
`SimpleLoop`, injective vertices, `Dd.region = loopRegion dartLoop` (proved there from winding numbers), proper corners, `SlopeIn ⊤`, the line `x = 1`
(only the peak `B = v 3` is on it), the wedge hypothesis (`peak_oriented`), clause (VS), `LeftCollar` at `B` (proved), `0 < oriP` at `B`, and the
abscissa hypotheses.  The reflex vertex `R = v 1` is off the line.
-/

namespace Erdos634.Draft.Wk25DartLemma3

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.CertCoord Erdos634.RegionDissection Erdos634.Laczkovich.L1990Loc
open Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk23Lemma3NCWit Erdos634.Draft.Wk25DartLoop
open Erdos634.Draft.Wk23ConvexAngleBridge Erdos634.Draft.Wk23ConvexAngleBridge2 Erdos634.Draft.Wk23ConvexAngleBridge2Wit
open Erdos634.Laczkovich.L1990A (Balance)
open Erdos634.Laczkovich.L1990F3

theorem dart_hreg : Dd.region = loopRegion dartLoop := loopRegion_dart.symm

/-- the only vertex of the loop on the line `x = 1` is `B = v 3`. -/
theorem on_line (j : Fin 4) (h : dartLoop.v j 0 = 1) : j = 3 := by
  fin_cases j <;> first
    | rfl
    | (exfalso; revert h; simp [dartLoop, dv, mkPt_zero, mkPt_one])

theorem hx1 : (1 : ℝ) ∈ absc Dd := by
  have := mem_absc Dd 0 2
  simpa [Dd, T1, mkTri_pts, mkPt_zero] using this

theorem hlo : ∃ y ∈ absc Dd, y < 1 := by
  refine ⟨0, ?_, one_pos⟩
  have := mem_absc Dd 0 0
  simpa [Dd, T1, mkTri_pts, mkPt_zero] using this

theorem hhi : ∃ z ∈ absc Dd, 1 < z := by
  refine ⟨2, ?_, by norm_num⟩
  have := mem_absc Dd 0 1
  simpa [Dd, T1, mkTri_pts, mkPt_zero] using this

theorem dart_hVS : ∀ j : Fin 4, dartLoop.v j 0 = 1 → ∀ y1 y2 : ℝ, y1 < dartLoop.v j 1 → dartLoop.v j 1 < y2 →
    ∃ t, y1 < t ∧ t < y2 ∧ mkPt 1 t ∈ interior Dd.region := by
  intro j hj y1 y2 h1 h2
  have h3 := on_line j hj
  subst h3
  have hv : dartLoop.v 3 = mkPt 1 3 := rfl
  rw [hv] at h1 h2
  exact (vertOK_peak (by simp [mkPt_zero])).2 y1 y2 h1 h2

theorem dart_hwedge : ∀ j : Fin 4, dartLoop.v j 0 = 1 → ∃ ε : ℝ, 0 < ε ∧ Dd.region ∩ Metric.ball (dartLoop.v j) ε =
    Wc (dartLoop.v j) (dartLoop.v (j + 1) - dartLoop.v j) (dartLoop.v (j - 1) - dartLoop.v j) ∩ Metric.ball (dartLoop.v j) ε := by
  intro j hj
  have h3 := on_line j hj
  subst h3
  obtain ⟨ε, hε, h, -, -⟩ := peak_oriented
  exact ⟨ε, hε, h⟩

/-- **Printed Lemma 3, angle form, for the dart as a `SimpleLoop`.** -/
theorem dart_angle_balance : Balance ⊤ (absc Dd) 1 :=
  lemma3_nc_print_angle Dd (by norm_num) dartLoop dv_inj dart_hreg dart_corner ⊤ (fun _ _ _ _ => Subfield.mem_top _)
    dart_hwedge dart_hVS hx1 hlo hhi

theorem dart_hccw : ∀ j : Fin 4, dartLoop.v j 0 = 1 → LeftCollar Dd.region (dartLoop.v j) (dartLoop.v (j + 1) - dartLoop.v j) := by
  intro j hj
  have h3 := on_line j hj
  subst h3
  obtain ⟨ε, hε, -, -, hcol⟩ := peak_oriented
  exact hcol

theorem dart_hconv : ∀ j : Fin 4, dartLoop.v j 0 = 1 → 0 < oriP (dartLoop.v (j - 1)) (dartLoop.v j) (dartLoop.v (j + 1)) := by
  intro j hj
  have h3 := on_line j hj
  subst h3
  show 0 < oriP (dv 2) (dv 3) (dv 0)
  simp only [oriP, dv0, dv2, dv3, mkPt_zero, mkPt_one]
  norm_num

/-- **Printed Lemma 3, counter-clockwise form, for the dart as a `SimpleLoop`.** -/
theorem dart_ccw_balance : Balance ⊤ (absc Dd) 1 :=
  lemma3_nc_print_ccw Dd (by norm_num) dartLoop dv_inj dart_hreg dart_corner ⊤ (fun _ _ _ _ => Subfield.mem_top _)
    dart_hccw dart_hconv dart_hVS hx1 hlo hhi

/-- bundle: all loop-level hypotheses, and both conclusions. -/
theorem dart_loop_witness :
    Function.Injective dartLoop.v ∧ Dd.region = loopRegion dartLoop ∧ (∀ i : Fin 4, oriP (dartLoop.v (i - 1)) (dartLoop.v i) (dartLoop.v (i + 1)) ≠ 0) ∧
    (∃ j : Fin 4, dartLoop.v j 0 = 1) ∧
    (∃ j : Fin 4, oriP (dartLoop.v (j - 1)) (dartLoop.v j) (dartLoop.v (j + 1)) < 0) ∧
    Balance ⊤ (absc Dd) 1 ∧ Balance ⊤ (absc Dd) 1 :=
  ⟨dv_inj, dart_hreg, dart_corner, ⟨3, by show (mkPt 1 3 : Plane) 0 = 1; simp [mkPt_zero]⟩,
    ⟨1, by
      show oriP (dv 0) (dv 1) (dv 2) < 0
      simp only [oriP, dv0, dv1, dv2, mkPt_zero, mkPt_one]
      norm_num⟩,
    dart_angle_balance, dart_ccw_balance⟩

end Erdos634.Draft.Wk25DartLemma3

#print axioms Erdos634.Draft.Wk25DartLemma3.dart_angle_balance
#print axioms Erdos634.Draft.Wk25DartLemma3.dart_ccw_balance
#print axioms Erdos634.Draft.Wk25DartLemma3.dart_loop_witness
