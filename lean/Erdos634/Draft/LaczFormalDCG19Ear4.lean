-- Draft/LaczFormalDCG19Ear4.lean -- STEP B5a of `thm4_simple_polygon`: the ear identity at the level of regions.  For a positively oriented triangle (u,v,w) and a vertex list R,
--   parity(u v w R) = parity(u w R) + [x in the open triangle], and parity is unchanged off the closed triangle.  Consequence `ear_region`: if the open triangle misses the
--   odd set of the cut polygon (u w R) (empty ear), then off the three edge lines the odd set of (u v w R) is the odd set of (u w R) with the open triangle added, disjointly.
--   This is the step "region(P) = region(P') ∪ T with disjoint interiors" GIVEN the emptiness hypothesis; proving the hypothesis from simplicity is B2b-B4 (open).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear2

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4

namespace Erdos634.Draft.LaczFormal4E

/-- The open triangle of a positively oriented `(u,v,w)`: all three orientations positive. -/
def openTri (u v w : Plane) : Set Plane := {x | 0 < oriP u v x ∧ 0 < oriP v w x ∧ 0 < oriP w u x}

theorem parL_ear_in (u v w : Plane) (R : List Plane) (x : Plane) (hA : 0 < oriP u v w) (hx : x ∈ openTri u v w) :
    parL (u :: v :: w :: R) x = parL (u :: w :: R) x + 1 := by
  rw [parL_ear, tri_par_in u v w x hA hx.1 hx.2.1 hx.2.2]

theorem parL_ear_out (u v w : Plane) (R : List Plane) (x : Plane) (hA : 0 < oriP u v w)
    (hx : oriP u v x < 0 ∨ oriP v w x < 0 ∨ oriP w u x < 0) :
    parL (u :: v :: w :: R) x = parL (u :: w :: R) x := by
  rw [parL_ear, tri_par_out u v w x hA hx, add_zero]

/-- Ear lemma at the level of odd sets (off the three edge lines): an empty ear is added disjointly. -/
theorem ear_region (u v w : Plane) (R : List Plane) (hA : 0 < oriP u v w)
    (hempty : ∀ x ∈ openTri u v w, parL (u :: w :: R) x = 0) (x : Plane)
    (h1 : oriP u v x ≠ 0) (h2 : oriP v w x ≠ 0) (h3 : oriP w u x ≠ 0) :
    parL (u :: v :: w :: R) x = 1 ↔ (parL (u :: w :: R) x = 1 ∨ x ∈ openTri u v w) := by
  by_cases hx : x ∈ openTri u v w
  · rw [parL_ear_in u v w R x hA hx, hempty x hx]; simp [hx]
  · have hneg : oriP u v x < 0 ∨ oriP v w x < 0 ∨ oriP w u x < 0 := by
      by_contra hc; push Not at hc
      exact hx ⟨lt_of_le_of_ne hc.1 (Ne.symm h1), lt_of_le_of_ne hc.2.1 (Ne.symm h2), lt_of_le_of_ne hc.2.2 (Ne.symm h3)⟩
    rw [parL_ear_out u v w R x hA hneg]; simp [hx]

theorem ear_disjoint (u v w : Plane) (R : List Plane)
    (hempty : ∀ x ∈ openTri u v w, parL (u :: w :: R) x = 0) :
    Disjoint {x | parL (u :: w :: R) x = 1} (openTri u v w) := by
  rw [Set.disjoint_left]
  intro x h1 h2
  have := hempty x h2
  simp only [Set.mem_setOf_eq] at h1
  rw [this] at h1; exact absurd h1 (by decide)

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.parL_ear_in
#print axioms Erdos634.Draft.LaczFormal4E.parL_ear_out
#print axioms Erdos634.Draft.LaczFormal4E.ear_region
#print axioms Erdos634.Draft.LaczFormal4E.ear_disjoint
