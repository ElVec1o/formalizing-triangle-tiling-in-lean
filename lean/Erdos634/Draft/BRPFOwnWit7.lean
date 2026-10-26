import Mathlib
import Erdos634.Draft.BRPFF
import Erdos634.Draft.BRPFOwnWit6

/-!
# BRPFOwnWit7: hypothesis witness for the leaf `reptile` (`SimilarTM D`), on a REAL dissection

NOTE, UNAUDITED.  Credit: Snover, Waiveris and Williams (reptilings), Beeson and Rosu (arXiv 2607.23453), Laczkovich, Bonfioli.
Formalization debt (non-vacuity of the own-route leaf hypotheses), not progress on the /goal outcomes.

The leaf is `reptile : forall N D, SimilarTM D -> Excl N`, where `SimilarTM D` says: for some `mu` and vertex permutation `tau`, every target angle equals the matching
model angle and every target opposite side is `mu` times the matching model side.  The witness is the trivial reptiling `N = 1` (`mu = 1`, `tau = id`): the 3-4-5 triangle
`T1` of `BRPFOwnWit6` tiled by itself (`selfDissection`).  Non-vacuity only (`Excl 1` is trivial); a nontrivial reptile `N = k^2` or `a^2 + b^2` is not claimed here.
The leaf `iso2` (`BRPFOwnWit6`) has exactly the hypotheses `TileAngles D alpha beta (pi/2)` and `TgtAngles D beta beta (2 alpha)`: angle relations only, no similarity or
isosceles-tile requirement, so the 3-4-5 witness satisfies them all.
-/

open scoped Classical

namespace Erdos634.Draft.BRPFOwnWit7

open Erdos634.Geometry Erdos634.Draft.TheoremPConditional Erdos634.Draft.BRPFOwnWit6
open Erdos634.RouteOneCrossing (selfDissection)

noncomputable def D1 : CongruentDissection 1 :=
  { toDissection := selfDissection T1, model := T1, tiles_congruent := fun _ => Tri.Congruent.refl T1 }

theorem D1_target : D1.target = T1 := rfl
theorem D1_model : D1.model = T1 := rfl

theorem reptile_witness : ∃ (N : ℕ) (D : CongruentDissection N), SimilarTM D :=
  ⟨1, D1, 1, 1, fun k => ⟨by rw [D1_target, D1_model]; rfl, by rw [D1_target, D1_model]; simp⟩⟩

end Erdos634.Draft.BRPFOwnWit7
