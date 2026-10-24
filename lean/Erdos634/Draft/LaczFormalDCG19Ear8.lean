-- Draft/LaczFormalDCG19Ear8.lean -- STEP B2b COMPLETE: `par_const_seg`: the even-odd parity of a simple polygon is constant along every segment that avoids the boundary.
--   (Ear5 per-edge cancellation, Ear6 telescoping over the cycle, Ear7 non-intersection => separation; here the bridge to `Plane` segments.)
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear7

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4

namespace Erdos634.Draft.LaczFormal4E

theorem par_const_seg_aux {n : ℕ} [NeZero n] (P : SimplePoly n) (x y : Plane) (hxy : x 1 ≤ y 1)
    (h : ∀ z ∈ segment ℝ x y, z ∉ P.boundary) : P.par x = P.par y := by
  refine par_seg P x y hxy (fun i => sepE_of_not_inter _ _ _ _ hxy ?_)
  rintro ⟨t, s, t0, t1, s0, s1, e0, e1⟩
  apply h (x + t • (y - x))
  · rw [segment_eq_image']; exact ⟨t, ⟨t0, t1⟩, rfl⟩
  · refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    have : x + t • (y - x) = P.v i + s • (P.v (i + 1) - P.v i) := by
      ext j; fin_cases j
      · simpa [toP] using e0
      · simpa [toP] using e1
    rw [this, segment_eq_image']; exact ⟨s, ⟨s0, s1⟩, rfl⟩

/-- Parity is constant along any segment missing the boundary. -/
theorem par_const_seg {n : ℕ} [NeZero n] (P : SimplePoly n) (x y : Plane)
    (h : ∀ z ∈ segment ℝ x y, z ∉ P.boundary) : P.par x = P.par y := by
  rcases le_total (x 1) (y 1) with hxy | hxy
  · exact par_const_seg_aux P x y hxy h
  · exact (par_const_seg_aux P y x hxy (by rwa [segment_symm])).symm

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.par_const_seg
