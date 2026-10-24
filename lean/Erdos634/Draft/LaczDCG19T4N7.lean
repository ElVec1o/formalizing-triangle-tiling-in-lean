-- Draft/LaczDCG19T4N7.lean -- DCG 19 Thm 4, true-vertex form (step 7): windP of `delLast P` equals windP of `P` off the edges; `loopRegion (delLast P hB) = loopRegion P`.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4; DCG 48 (2012), Sect. 6), Beeson-Zhang.
import Erdos634.Draft.LaczDCG19T4N6

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4
open Fin.NatCast
open Erdos634.Draft.LaczFormal.WN (windP wind turnSum angStep edgeSetP edgeSet mem_segment_toC)
local notation "tC" => Erdos634.Draft.LaczFormal.WN.toC

namespace Erdos634.Draft.LaczFormal4E

variable {j : ℕ}

theorem windP_delLast (P : SimpleLoop (j + 4))
    (hB : P.v (Fin.last (j + 3)) ∈ segment ℝ (P.v (Fin.last (j + 2)).castSucc) (P.v 0))
    (z : Plane) (hz : z ∉ edgeSetP P.v) : windP (delLast P hB).v z = windP P.v z := by
  have hzac : z ∉ segment ℝ (P.v (Fin.last (j + 2)).castSucc) (P.v 0) := by
    intro h
    apply hz
    rcases seg_split _ _ _ hB h with h' | h'
    · refine Set.mem_iUnion.2 ⟨(Fin.last (j + 2)).castSucc, ?_⟩
      rw [cs_last_add_one]; exact h'
    · refine Set.mem_iUnion.2 ⟨Fin.last (j + 3), ?_⟩
      rw [last_add_one'']; exact h'
  have hkey := arg_add_seg (tC (P.v (Fin.last (j + 2)).castSucc)) (tC (P.v (Fin.last (j + 3)))) (tC (P.v 0)) (tC z)
    ((mem_segment_toC _ _ _).1 hB) (fun h => hzac ((mem_segment_toC _ _ _).2 h))
  unfold windP wind turnSum angStep
  congr 1
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (n := j + 3), Fin.sum_univ_castSucc (n := j + 2)]
  have hmid : ∀ i : Fin (j + 2), Complex.arg ((tC (P.v ((i.castSucc.castSucc : Fin (j + 4)) + 1)) - tC z) / (tC (P.v i.castSucc.castSucc) - tC z))
      = Complex.arg ((tC (P.v (i.castSucc + 1).castSucc) - tC z) / (tC (P.v i.castSucc.castSucc) - tC z)) := by
    intro i
    rw [cs_add_one i.castSucc (Fin.castSucc_lt_last i).ne]
  simp only [hmid]
  have e1 : ((Fin.last (j + 2)).castSucc : Fin (j + 4)) + 1 = Fin.last (j + 3) := cs_last_add_one
  have e2 : (Fin.last (j + 2) : Fin (j + 3)) + 1 = 0 := last_add_one'
  simp only [e1, last_add_one'', e2, Fin.castSucc_zero, delLast_v]
  rw [← hkey]
  ring

theorem loopRegion_delLast (P : SimpleLoop (j + 4))
    (hB : P.v (Fin.last (j + 3)) ∈ segment ℝ (P.v (Fin.last (j + 2)).castSucc) (P.v 0)) :
    loopRegion (delLast P hB) = loopRegion P := by
  unfold loopRegion
  congr 1
  ext z
  simp only [Set.mem_setOf_eq, edgeSetP_delLast]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← windP_delLast P hB z h1]; exact h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [windP_delLast P hB z h1]; exact h2⟩

end Erdos634.Draft.LaczFormal4E
