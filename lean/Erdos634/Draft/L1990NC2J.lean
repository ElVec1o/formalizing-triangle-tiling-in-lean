import Mathlib
import Erdos634.Draft.L1990NC2I

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 1 -- non-convex part NC2-J: the witness and the instance of Theorem 1

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorem 1; DCG 19 (1998)), Beeson-Zhang.

`polyHyp_DL`: `PolyHyp` holds for the three-tile dissection `DL` of the L-shaped hexagon (reflex vertex `(1,1)`), so
`laczkovich1990_thm1_polygon` is not vacuous.  `thm1_Lhexagon` is its instance.
-/

namespace Erdos634.Laczkovich.L1990NC2

open Set Erdos634.Geometry Erdos634.CertCoord Erdos634.RegionDissection
open Erdos634.Draft.LaczFormal4E Erdos634.Draft.LaczFormal4
open Erdos634.Laczkovich.L1990G Erdos634.Laczkovich.L1990H Erdos634.Laczkovich.L1990I Erdos634.Laczkovich.L1990J
open Erdos634.Laczkovich.L1990K Erdos634.Laczkovich.L1990L Erdos634.Laczkovich.L1990T1D

theorem polyHyp_DL : PolyHyp DL.toRegionDissection Pv Qv := by
  have hreg : DL.toRegionDissection.region = hexSet := DL_region_eq_hexSet
  refine ⟨⟨0⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i h
    have h0 := congrArg (fun p : Plane => p 0) h
    have h1 := congrArg (fun p : Plane => p 1) h
    fin_cases i <;> (norm_num [Pv, Qv] at h0 <;> norm_num [Pv, Qv] at h1)
  · intro i z hz
    rw [hreg]
    exact ⟨subset_closure (seg_in_hex i hz), seg_not_int i hz⟩
  · rw [hreg]; exact front_hex
  · exact fun i j z hij hzi hzj => meet_hex i j z hij hzi hzj
  · intro i
    fin_cases i
    · exact ⟨⟨0, 0, by simpa [Pv0] using tile_pt 0 0 0 0 (by simp [xs]) (by simp [ys])⟩,
        ⟨0, 1, by simpa [Qv0] using tile_pt 0 1 2 0 (by simp [xs]) (by simp [ys])⟩⟩
    · exact ⟨⟨0, 1, by simpa [Pv1] using tile_pt 0 1 2 0 (by simp [xs]) (by simp [ys])⟩,
        ⟨1, 0, by simpa [Qv1] using tile_pt 1 0 2 1 (by simp [xs]) (by simp [ys])⟩⟩
    · exact ⟨⟨1, 0, by simpa [Pv2] using tile_pt 1 0 2 1 (by simp [xs]) (by simp [ys])⟩,
        ⟨1, 2, by simpa [Qv2] using tile_pt 1 2 1 1 (by simp [xs]) (by simp [ys])⟩⟩
    · exact ⟨⟨1, 2, by simpa [Pv3] using tile_pt 1 2 1 1 (by simp [xs]) (by simp [ys])⟩,
        ⟨2, 0, by simpa [Qv3] using tile_pt 2 0 1 2 (by simp [xs]) (by simp [ys])⟩⟩
    · exact ⟨⟨2, 0, by simpa [Pv4] using tile_pt 2 0 1 2 (by simp [xs]) (by simp [ys])⟩,
        ⟨2, 2, by simpa [Qv4] using tile_pt 2 2 0 2 (by simp [xs]) (by simp [ys])⟩⟩
    · exact ⟨⟨2, 2, by simpa [Pv5] using tile_pt 2 2 0 2 (by simp [xs]) (by simp [ys])⟩,
        ⟨0, 0, by simpa [Qv5] using tile_pt 0 0 0 0 (by simp [xs]) (by simp [ys])⟩⟩
  · intro V hV
    rw [hreg]; exact pre_hex V hV

/-- **Theorem 1 of Laczkovich (1990) for the L-shaped hexagon** (non-convex, reflex vertex), arbitrary triangular tiles. -/
theorem thm1_Lhexagon :
    (∀ (e : Fin 6) (j : Fin 3) (l : Fin 3), DirRel (allAngles DL.toRegionDissection)
        (Qv e - Pv e) (side (DL.toRegionDissection.tile j) l)) ∧
    (∀ (i : Fin 3) (k : Fin 3), (DL.toRegionDissection.tile i).pts k 0 ∈ thm1PolyField2 DL.toRegionDissection Pv Qv ∧
      (DL.toRegionDissection.tile i).pts k 1 ∈ thm1PolyField2 DL.toRegionDissection Pv Qv) :=
  laczkovich1990_thm1_polygon polyHyp_DL

end Erdos634.Laczkovich.L1990NC2

#print axioms Erdos634.Laczkovich.L1990NC2.polyHyp_DL
#print axioms Erdos634.Laczkovich.L1990NC2.thm1_Lhexagon
