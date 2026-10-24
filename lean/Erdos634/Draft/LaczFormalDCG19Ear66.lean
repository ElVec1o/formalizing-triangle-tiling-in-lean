-- Draft/LaczFormalDCG19Ear66.lean -- `ear_dissection`: the EAR STEP of the induction producing a RegionDissection by n-2 triangles (glue with `unionRegion`).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear65

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection
open Erdos634.Draft.LaczFormal4
open Fin.NatCast

namespace Erdos634.Draft.LaczFormal4E

theorem ear_dissection {m : ℕ} (P : SimpleLoop (m + 3)) (hm : 1 ≤ m) (hA : 0 < oriP (VNL P (m + 2)) (VNL P 0) (VNL P 1))
    (hleft : ∀ i : Fin (m + 3), (VNL P 0) 0 ≤ (P.v i) 0)
    (hempty : ∀ t : ℕ, 2 ≤ t → t ≤ m + 1 → OutTri (VNL P (m + 2)) (VNL P 0) (VNL P 1) (VNL P t))
    (ih : ∃ (N1 : ℕ) (E1 : RegionDissection N1), N1 + 2 = m + 2 ∧ E1.region = loopRegion (cutLoop P hm hA hempty)) :
    ∃ (N : ℕ) (E : RegionDissection N), N + 2 = m + 3 ∧ E.region = loopRegion P := by
  obtain ⟨N1, E1, hN, hreg⟩ := ih
  obtain ⟨heq, hdisj⟩ := ear_region_eq P hm hA hleft hempty
  refine ⟨N1 + 1, unionRegion E1 (oneTile _ _ _ hA) (by rw [hreg]; exact hdisj), by omega, ?_⟩
  rw [unionRegion_region, hreg, heq]
  rfl

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.ear_dissection
