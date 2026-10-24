import Mathlib
import Erdos634.Draft.L1990NC2E
import Erdos634.Draft.LaczFormalDCG19Ear95

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 1 -- non-convex part NC3-A: connectedness gluing lemmas

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorem 1), Beeson-Zhang.

`GoodP S`: `S` minus any finite set is preconnected.  Convex sets with interior are good; two good sets with infinite
intersection have a good union; closed triangles are good.
-/

namespace Erdos634.Laczkovich.L1990NC3

open Set Erdos634.Geometry

def GoodP (S : Set Plane) : Prop := ∀ V : Set Plane, V.Finite → IsPreconnected (S \ V)

theorem goodP_convex {S : Set Plane} (hc : Convex ℝ S) (hint : (interior S).Nonempty) : GoodP S := by
  intro V hV
  exact Erdos634.Laczkovich.L1990NC2.preconnected_diff_finite_star isOpen_interior hint interior_subset
    (fun k hk x hx => hc.segment_subset hx (interior_subset hk)) hV

theorem goodP_union {A B : Set Plane} (hA : GoodP A) (hB : GoodP B) (hI : (A ∩ B).Infinite) : GoodP (A ∪ B) := by
  intro V hV
  obtain ⟨x, ⟨hxA, hxB⟩, hxV⟩ := (hI.diff hV).nonempty
  rw [Set.union_diff_distrib]
  exact IsPreconnected.union x ⟨hxA, hxV⟩ ⟨hxB, hxV⟩ (hA V hV) (hB V hV)

theorem segment_infinite {u w : Plane} (h : u ≠ w) : (segment ℝ u w).Infinite := by
  rw [segment_eq_image']
  refine Set.Infinite.image ?_ (Set.Icc_infinite zero_lt_one)
  intro a _ b _ hab
  have := add_left_cancel hab
  exact smul_left_injective ℝ (sub_ne_zero.mpr h.symm) this

theorem goodP_closedTri (u v w : Plane) (hA : 0 < Erdos634.Draft.LaczFormal4E.oriP u v w) :
    GoodP (Erdos634.Draft.LaczFormal4E.closedTri u v w) := by
  refine goodP_convex (Erdos634.Draft.LaczFormal4E.closedTri_convex u v w) ?_
  rw [← Erdos634.Draft.LaczFormal4E.carrier_triOf u v w hA]
  exact Tri.interior_nonempty _

end Erdos634.Laczkovich.L1990NC3

#print axioms Erdos634.Laczkovich.L1990NC3.goodP_closedTri
#print axioms Erdos634.Laczkovich.L1990NC3.goodP_union
