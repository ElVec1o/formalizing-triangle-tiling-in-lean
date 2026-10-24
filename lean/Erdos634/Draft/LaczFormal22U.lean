import Erdos634.Draft.LaczFormal23ZA
import Erdos634.Draft.LaczFormal23WitA

/-!
# Laczkovich, Combinatorica 10 (1990), Lemma 22 in the printed (unlabelled, arbitrary rectangle) form

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Lemma 22, p.295), Beeson-Zhang.  Formalization debt, not /goal progress.

Printed: "Lemma 22.  If a triangle A tiles a rectangle then either A is a right triangle or the angles of A are rational multiples of pi."
("A tiles P" = P is dissected into triangles similar to A, not necessarily congruent, not assuming any labelling or axis-alignment.)

`lemma22_unlabelled`: for a `SimilarRegionDissection` (tiles equiangular to a model triangle, vertex correspondence NOT given) whose region is an
arbitrary rectangle `pgramSet O u w` (`u, w` nonzero and perpendicular), the model has a right angle or every model angle is `q * pi`, `q : Q`.
Obtained from the labelled axis-aligned form `L23G.lemma22_labelled` (through `L23Z.rat_angles_S`) after the similarity normalisation of `L23ZA.thm23_similar`.
Witness (`witSim`, the 8-tile dissection of the `sqrt 3 x 1` rectangle by (pi/6, pi/6, 2pi/3) triangles): all hypotheses hold, the right-angle branch is false,
the rational branch is returned.
-/

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.RegionDissection

namespace Erdos634.Laczkovich.L22U

open Erdos634.Laczkovich.L1990N (Rect)
open Erdos634.Laczkovich.L23Y (SimilarRegionDissection)
open Erdos634.Laczkovich.L23ZA (simS pgram_pos_S)

theorem lemma22_unlabelled {N : ℕ} (C : SimilarRegionDissection N) (O u w : Plane) (hu : u ≠ 0) (hw : w ≠ 0)
    (hperp : u 0 * w 0 + u 1 * w 1 = 0)
    (hreg : C.region = Erdos634.Draft.LaczFormal.Thm21.pgramSet O u w) :
    (∃ l, angleAt C.model l = Real.pi / 2) ∨ ∀ l, ∃ q : ℚ, angleAt C.model l = (q : ℝ) * Real.pi := by
  by_cases hr : ∃ l, angleAt C.model l = Real.pi / 2
  · exact Or.inl hr
  right
  push Not at hr
  obtain ⟨A, c, hc, v, h', hh', himg⟩ := Erdos634.Laczkovich.L1990Z.sim_pgram O u w hu hw hperp
  have hreg' : (simS C A c hc v).region = Rect 1 h' := by
    show Erdos634.Laczkovich.L1990Z.simE A c hc.ne' v '' C.region = _
    rw [hreg, himg]
  obtain ⟨n, A', hn, -, hA⟩ := Erdos634.Laczkovich.L23Z.rat_angles_S (simS C A c hc v) hh' hreg' hr
  intro l
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨(A' l : ℚ) / n, ?_⟩
  have h := hA l
  change angleAt C.model l = _ at h
  rw [h]; push_cast; field_simp

section Wit
open Erdos634.CertCoord Erdos634.CertGeom Erdos634.Laczkovich.L23WitA
local notation "S3" => Real.sqrt 3

/-- Non-vacuity: the 8-tile (pi/6, pi/6, 2pi/3) dissection of the `sqrt 3 x 1` rectangle satisfies every hypothesis, has no right angle, and the
conclusion's rational branch is obtained. -/
theorem lemma22_witness : ∀ l, ∃ q : ℚ, angleAt witSim.model l = (q : ℝ) * Real.pi := by
  have hu : (mkPt S3 0 : Plane) ≠ 0 := by
    intro h; have := congrArg (fun p : Plane => p 0) h; simp [mkPt_zero] at this
  have hw : (mkPt 0 1 : Plane) ≠ 0 := by
    intro h; have := congrArg (fun p : Plane => p 1) h; simp [mkPt_one] at this
  rcases lemma22_unlabelled witSim 0 (mkPt S3 0) (mkPt 0 1) hu hw
    (by simp [mkPt_zero, mkPt_one]) witSim_region with h | h
  · exact absurd h witSim_no_right
  · exact h
end Wit

end Erdos634.Laczkovich.L22U

#print axioms Erdos634.Laczkovich.L22U.lemma22_unlabelled
#print axioms Erdos634.Laczkovich.L22U.lemma22_witness
