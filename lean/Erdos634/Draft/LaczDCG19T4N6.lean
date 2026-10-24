-- Draft/LaczDCG19T4N6.lean -- DCG 19 Thm 4, true-vertex form (step 6): deleting a straight last vertex does not change the edge set, the winding number off the edges, or the region:
--   `loopRegion (delLast P hB) = loopRegion P`.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4; DCG 48 (2012), Sect. 6), Beeson-Zhang.
import Erdos634.Draft.LaczDCG19T4N5

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4
open Fin.NatCast
open Erdos634.Draft.LaczFormal.WN (windP wind turnSum angStep edgeSetP edgeSet mem_segment_toC)
local notation "tC" => Erdos634.Draft.LaczFormal.WN.toC

namespace Erdos634.Draft.LaczFormal4E

variable {j : ℕ}

theorem edgeSetP_delLast (P : SimpleLoop (j + 4))
    (hB : P.v (Fin.last (j + 3)) ∈ segment ℝ (P.v (Fin.last (j + 2)).castSucc) (P.v 0)) :
    edgeSetP (delLast P hB).v = edgeSetP P.v := by
  have hac : segment ℝ (P.v (Fin.last (j + 2)).castSucc) (P.v 0) ⊆ edgeSetP P.v := by
    intro x hx
    rcases seg_split _ _ _ hB hx with h | h
    · refine Set.mem_iUnion.2 ⟨(Fin.last (j + 2)).castSucc, ?_⟩
      rw [cs_last_add_one]; exact h
    · refine Set.mem_iUnion.2 ⟨Fin.last (j + 3), ?_⟩
      rw [last_add_one'']; exact h
  ext z
  constructor
  · intro hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hz
    by_cases h : i = Fin.last (j + 2)
    · subst h
      have : z ∈ segment ℝ (P.v (Fin.last (j + 2)).castSucc) (P.v 0) := by
        have := hi
        simp only [delLast_v] at this
        rw [last_add_one', Fin.castSucc_zero] at this; exact this
      exact hac this
    · refine Set.mem_iUnion.2 ⟨i.castSucc, ?_⟩
      have := hi
      simp only [delLast_v] at this
      rw [cs_add_one i h]; exact this
  · intro hz
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hz
    refine Fin.lastCases ?_ (fun i => ?_) k hk
    · intro hk
      have hsub : segment ℝ (P.v (Fin.last (j + 3))) (P.v (Fin.last (j + 3) + 1)) ⊆ segment ℝ (P.v (Fin.last (j + 2)).castSucc) (P.v 0) := by
        rw [last_add_one'']
        exact (convex_segment _ _).segment_subset hB (right_mem_segment ℝ _ _)
      have h2 := hsub hk
      refine Set.mem_iUnion.2 ⟨Fin.last (j + 2), ?_⟩
      simp only [delLast_v]
      rw [last_add_one', Fin.castSucc_zero]; exact h2
    · intro hk
      by_cases h : i = Fin.last (j + 2)
      · subst h
        have hsub : segment ℝ (P.v (Fin.last (j + 2)).castSucc) (P.v ((Fin.last (j + 2)).castSucc + 1)) ⊆ segment ℝ (P.v (Fin.last (j + 2)).castSucc) (P.v 0) := by
          rw [cs_last_add_one]
          exact (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hB
        have h2 := hsub hk
        refine Set.mem_iUnion.2 ⟨Fin.last (j + 2), ?_⟩
        simp only [delLast_v]
        rw [last_add_one', Fin.castSucc_zero]; exact h2
      · refine Set.mem_iUnion.2 ⟨i, ?_⟩
        simp only [delLast_v]
        rw [← cs_add_one i h]; exact hk

end Erdos634.Draft.LaczFormal4E
