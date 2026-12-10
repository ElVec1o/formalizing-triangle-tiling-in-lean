import Mathlib
import Erdos634.Draft.LaczFormal23G
import Erdos634.Draft.LaczFormal23ZA
import Erdos634.Draft.LaczFormal23WitB2

/-!
# LaczWrap 5: Laczkovich, Combinatorica 10 (1990), Lemma 22 for an arbitrary rectangle (2026-11-21)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.
Credit: Laczkovich (Combinatorica 10 (1990), Lemma 22, p.296), Beeson-Zhang.  Wrapper from the axis-parallel case
`L23G.lemma22_labelled` through the similarity normalisation `L1990Z.sim_pgram` (the same step as `L23ZA.thm23_similar`);
statement-match read READ_LACZ_L1990-Lemma22_2026-11-21.md (frame difference `Rect W H` versus an arbitrary rectangle).

* `lemma22_pgram` : `R` a `RegionDissection` of an arbitrary rectangle `pgramSet O u w` (`u, w <> 0`, `u . w = 0`), all tiles
  carrying the angles `a 0, a 1, a 2` (some order per tile), `a l > 0`, `sum a = pi`: either some `a l = pi/2` or every `a l` is a
  rational multiple of pi.  (Printed: "if a triangle tiles a rectangle then it is a right triangle or its angles are rational
  multiples of pi", `Delta tiles P` = P is dissected into finitely many triangles similar to Delta.)
* `lemma22_similar` : the same stated for a `SimilarRegionDissection` (model `Delta`, tiles similar to it, any N).
* Non-vacuity: `lemma22_witness_right` (unit square, two right isosceles tiles: first disjunct) and `lemma22_witness_rational`
  (the 74-tile dissection `witSim` of the square of side `1 + 3 sqrt 2` by triangles of angles (pi/8, pi/4, 5pi/8): no right angle,
  so the second disjunct is the conclusion obtained).
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.TilePlacement Erdos634.RegionDissection

namespace Erdos634.Draft.LaczWrapL22

open Erdos634.Laczkovich.L1990Z (simE mapRA mapTriA angleAt_mapTriA sim_pgram)
open Erdos634.Draft.LaczFormal.Thm21 (pgramSet)

/-- **Lemma 22 for an arbitrary rectangle** (labelled form). -/
theorem lemma22_pgram {N : ℕ} (R : RegionDissection N) (lab : Fin N → Equiv.Perm (Fin 3)) (a : Fin 3 → ℝ)
    (O u w : Plane) (hu : u ≠ 0) (hw : w ≠ 0) (hperp : u 0 * w 0 + u 1 * w 1 = 0)
    (hreg : R.region = pgramSet O u w)
    (hlab : ∀ i k, angleAt (R.tile i) k = a (lab i k))
    (hpos : ∀ l, 0 < a l) (hsum : ∑ l, a l = Real.pi) :
    (∃ l, a l = Real.pi / 2) ∨ ∀ l, ∃ q : ℚ, a l = q * Real.pi := by
  by_cases hr : ∃ l, a l = Real.pi / 2
  · exact Or.inl hr
  right
  push Not at hr
  obtain ⟨A, c, hc, v, h', hh', himg⟩ := sim_pgram O u w hu hw hperp
  have hreg' : (mapRA (simE A c hc.ne' v) R).region = Erdos634.Laczkovich.L1990N.Rect 1 h' := by
    show simE A c hc.ne' v '' R.region = _
    rw [hreg, himg]
  exact Erdos634.Laczkovich.L23G.lemma22_labelled (mapRA (simE A c hc.ne' v) R) lab a one_pos hh' hreg'
    (fun i k => by
      show angleAt (mapTriA (simE A c hc.ne' v) (R.tile i)) k = _
      rw [angleAt_mapTriA A c hc v]
      exact hlab i k) hpos hsum hr

/-- **Lemma 22 for an arbitrary rectangle**, in the printed form: `Delta` (the model) tiles the rectangle by similar triangles. -/
theorem lemma22_similar {N : ℕ} (C : Erdos634.Laczkovich.L23Y.SimilarRegionDissection N) (O u w : Plane) (hu : u ≠ 0)
    (hw : w ≠ 0) (hperp : u 0 * w 0 + u 1 * w 1 = 0) (hreg : C.region = pgramSet O u w) :
    (∃ l, angleAt C.model l = Real.pi / 2) ∨ ∀ l, ∃ q : ℚ, angleAt C.model l = q * Real.pi :=
  lemma22_pgram C.toRegionDissection (Erdos634.Laczkovich.L23Y.labOf C) (fun l => angleAt C.model l) O u w hu hw hperp hreg
    (fun i k => Erdos634.Laczkovich.L23Y.labOf_spec C i k)
    (fun l => Erdos634.MarchFlank.cornerAngle_pos C.model l) (Erdos634.Laczkovich.L23L.angleAt_sum C.model)

/-- non-vacuity (right branch): the unit square cut into two right isosceles triangles. -/
theorem lemma22_witness_right :
    (∃ l, angleAt (Erdos634.Laczkovich.L23ZA.ofCongruent Erdos634.Laczkovich.L1990Z.sqC).model l = Real.pi / 2) ∨
      ∀ l, ∃ q : ℚ, angleAt (Erdos634.Laczkovich.L23ZA.ofCongruent Erdos634.Laczkovich.L1990Z.sqC).model l = q * Real.pi := by
  refine lemma22_similar (Erdos634.Laczkovich.L23ZA.ofCongruent Erdos634.Laczkovich.L1990Z.sqC) 0 (mkPt 1 0) (mkPt 0 1) ?_ ?_
    (by simp [mkPt_zero, mkPt_one]) ?_
  · intro h; have := congrArg (fun p : Plane => p 0) h; simp [mkPt_zero] at this
  · intro h; have := congrArg (fun p : Plane => p 1) h; simp [mkPt_one] at this
  · exact (Erdos634.Laczkovich.L1990Z.sqC_region).trans (Erdos634.Laczkovich.L1990Z.Rect_eq_pgram 1 1 one_pos one_pos)

/-- non-vacuity (rational branch): no right angle in `witSim` (pi/8, pi/4, 5pi/8), so Lemma 22 returns rational angles. -/
theorem lemma22_witness_rational :
    ∀ l, ∃ q : ℚ, angleAt Erdos634.Laczkovich.L23WitB.witSim.model l = q * Real.pi := by
  have hL := Erdos634.Laczkovich.L23WitB.hLpos
  refine (lemma22_similar Erdos634.Laczkovich.L23WitB.witSim 0 _ _ ?_ ?_ ?_
    Erdos634.Laczkovich.L23WitB.witSim_region).resolve_left Erdos634.Laczkovich.L23WitB.witSim_no_right
  · intro h; have := congrArg (fun p : Plane => p 0) h
    simp [mkPt_zero] at this; exact hL.ne' this
  · intro h; have := congrArg (fun p : Plane => p 1) h
    simp [mkPt_one] at this; exact hL.ne' this
  · simp [mkPt_zero, mkPt_one]

end Erdos634.Draft.LaczWrapL22

#print axioms Erdos634.Draft.LaczWrapL22.lemma22_pgram
#print axioms Erdos634.Draft.LaczWrapL22.lemma22_similar
#print axioms Erdos634.Draft.LaczWrapL22.lemma22_witness_right
#print axioms Erdos634.Draft.LaczWrapL22.lemma22_witness_rational
