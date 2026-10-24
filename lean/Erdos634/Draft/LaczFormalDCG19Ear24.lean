-- Draft/LaczFormalDCG19Ear24.lean -- `SimpleLoop n`: a SimplePoly WITHOUT the orientation field (the parity machinery never used it).  Needed because the cut polygon of an ear
--   has no a-priori orientation proof.  `SimplePoly.toLoop` forgets it.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear23

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4

namespace Erdos634.Draft.LaczFormal4E

structure SimpleLoop (n : ℕ) [NeZero n] where
  v : Fin n → Plane
  three_le : 3 ≤ n
  nonadj : ∀ i j : Fin n, j ≠ i → j ≠ i + 1 → j + 1 ≠ i → Disjoint (segment ℝ (v i) (v (i + 1))) (segment ℝ (v j) (v (j + 1)))
  adj : ∀ i : Fin n, segment ℝ (v i) (v (i + 1)) ∩ segment ℝ (v (i + 1)) (v (i + 2)) = {v (i + 1)}

def SimplePoly.toLoop {n : ℕ} [NeZero n] (P : SimplePoly n) : SimpleLoop n := ⟨P.v, P.three_le, P.nonadj, P.adj⟩

end Erdos634.Draft.LaczFormal4E
