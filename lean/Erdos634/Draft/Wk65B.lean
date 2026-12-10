import Mathlib
import Erdos634.Draft.Wk65A
import Erdos634.Draft.Wk47I

/-!
# Wk65B: the density of a dissection of a polygon region at a true corner is the interior angle (atom T3-0b)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich (DCG 19 (1998), Theorem 3 proof, equation (1)).
* `cornerAngle_bounds`, `intAngle_bounds`: at a proper corner `0 < intAngle < 2 pi` and `intAngle != pi`.
* `dens_corner` (**the local fact L1 for both convex and reflex corners**): for a counterclockwise simple loop `P` with proper corners and any
  `RegionDissection` `R` with `R.region = loopRegion P`, the summed tile local angle at `v j` equals `Wk48.intAngle P.v j`.
-/

namespace Erdos634.Draft.Wk65

open scoped Classical Fin.NatCast
open MeasureTheory
open Erdos634.Geometry Erdos634.RegionDissection
open Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48
open Erdos634.Draft.Wk25Shoe (shoe)

theorem cornerAngle_bounds (a V b : Plane) (hc : oriP a V b ≠ 0) :
    0 < cornerAngle a V b ∧ cornerAngle a V b < Real.pi := by
  have := Erdos634.Draft.Wk23ConvexAngleBridge.angle_pos_lt_pi (Erdos634.Draft.Wk23ConvexAngleBridge.crs_ne_of_oriP hc)
  unfold cornerAngle EuclideanGeometry.angle
  simpa [vsub_eq_sub] using this

theorem intAngle_bounds {n : ℕ} [NeZero n] (v : Fin n → Plane) (j : Fin n)
    (hc : oriP (v (j - 1)) (v j) (v (j + 1)) ≠ 0) :
    0 < intAngle v j ∧ intAngle v j < 2 * Real.pi ∧ intAngle v j ≠ Real.pi := by
  have hpi := Real.pi_pos
  obtain ⟨h0, h1⟩ := cornerAngle_bounds _ _ _ hc
  unfold intAngle
  split_ifs with h
  · exact ⟨h0, by linarith, h1.ne⟩
  · refine ⟨by linarith, by linarith, ?_⟩
    intro he; linarith

/-- **L1.** the summed tile local angle at a true corner of the polygon is the interior angle. -/
theorem dens_corner {N m : ℕ} (R : RegionDissection N) (hN : 0 < N) (P : SimpleLoop (m + 3)) (hs : 0 < shoe P.v)
    (hcorner : ∀ i : Fin (m + 3), oriP (P.v (i - 1)) (P.v i) (P.v (i + 1)) ≠ 0)
    (hreg : R.region = loopRegion P) (j : Fin (m + 3)) :
    ∑ i, (R.tile i).localAngle (P.v j) = intAngle P.v j := by
  have hinj : Function.Injective P.v := Erdos634.Draft.Wk47I.inj_of_corner P hcorner
  rcases lt_or_gt_of_ne (hcorner j) with hneg | hpos
  · haveI : NeZero N := ⟨hN.ne'⟩
    rw [dens_reflex R (by omega) P hs hinj hreg hcorner j hneg]
    unfold intAngle
    rw [if_neg (not_le.mpr hneg)]
  · obtain ⟨ρ, hρ, hiff⟩ := Erdos634.Draft.Wk47B.region_local_loop P hs hcorner R hreg j hpos
    have h := Erdos634.Draft.LaczFormal.RG.sum_localAngle_tri R hN
      (triOf (P.v (j - 1)) (P.v j) (P.v (j + 1)) hpos) hρ hiff
    have e : (triOf (P.v (j - 1)) (P.v j) (P.v (j + 1)) hpos).localAngle (P.v j) = cornerAngle (P.v (j - 1)) (P.v j) (P.v (j + 1)) :=
      Erdos634.Draft.Wk47D.localAngle_triOf hpos
    rw [h, e]
    unfold intAngle
    rw [if_pos hpos.le]

end Erdos634.Draft.Wk65

#print axioms Erdos634.Draft.Wk65.intAngle_bounds
#print axioms Erdos634.Draft.Wk65.dens_corner
