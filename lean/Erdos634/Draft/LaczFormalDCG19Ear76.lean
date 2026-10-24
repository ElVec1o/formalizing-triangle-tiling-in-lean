-- Draft/LaczFormalDCG19Ear76.lean -- `thm4_simple_polygon_of_anglesum`: Laczkovich DCG 19 (1998), Theorem 4 for a simple polygon (SimpleLoop, injective vertices, k ≥ 3), CARRYING ONLY the angle-sum fact (H2):
--   for the dissections E of the polygon region by triangles, the corner set is nonempty and  sum_{corners} dens < #corners * pi.
--   (H1, the existence of a RegionDissection of loopRegion P by k-2 triangles, is PROVED: `exists_dissection`.)
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear75

open scoped Classical
open MeasureTheory Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.Draft.LaczFormal.RG
open Erdos634.Draft.LaczFormal4

namespace Erdos634.Draft.LaczFormal4E

/-- The angle-sum fact (H2) for a simple polygon: every triangle dissection of its region has a nonempty corner set whose density sum is below (#corners) pi
(for a simple polygon with n' true corners the sum is (n'-2) pi). -/
def AngleSumFact {k : ℕ} [NeZero k] (P : SimpleLoop k) : Prop :=
  ∀ (N : ℕ) (E : RegionDissection N), E.region = loopRegion P → 0 < N →
    0 < (cornerSet E).card ∧ ∑ X ∈ cornerSet E, dens E X < ((cornerSet E).card : ℝ) * Real.pi

theorem thm4_simple_polygon_of_anglesum {k : ℕ} [NeZero k] (hk : 3 ≤ k) (P : SimpleLoop k) (hinj : Function.Injective P.v)
    (hH2 : AngleSumFact P) :
    ∃ n : ℕ, 0 < n ∧ (TriplesR (loopRegion P)).Finite ∧ (TriplesR (loopRegion P)).ncard ≤ (144 * 121 ^ 4 + 2101 ^ 4) * n ^ 6 := by
  obtain ⟨N, E, hN, hE⟩ := exists_dissection k hk P hinj
  have hN0 : 0 < N := by omega
  obtain ⟨hM, hsum⟩ := hH2 N E hE hN0
  have := thm4_simple_polygon P E hE hN0 hM hsum
  exact ⟨(cornerSet E).card, hM, this⟩

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.thm4_simple_polygon_of_anglesum
