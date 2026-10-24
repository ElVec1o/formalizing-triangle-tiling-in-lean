-- Draft/LaczFormalDCG19Ear43.lean -- STEP D4a: (1) `ear_or_split`: at a vertex 0 with positively oriented ear triangle, either every other vertex is strictly outside the closed triangle (empty ear)
--   or some index t gives a SplitHyp (deepest vertex of the closed triangle); (2) rotation of a SimpleLoop (`rotLoop`) preserves simplicity and `parF`.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear42

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4
open Fin.NatCast

namespace Erdos634.Draft.LaczFormal4E

theorem ear_or_split {m : ℕ} (P : SimpleLoop (m + 3)) (hm : 1 ≤ m) (hA : 0 < oriP (VNL P (m + 2)) (VNL P 0) (VNL P 1)) :
    (∀ t : ℕ, 2 ≤ t → t ≤ m + 1 → OutTri (VNL P (m + 2)) (VNL P 0) (VNL P 1) (VNL P t)) ∨ ∃ t, SplitHyp P t := by
  by_cases h : ∀ t : ℕ, 2 ≤ t → t ≤ m + 1 → OutTri (VNL P (m + 2)) (VNL P 0) (VNL P 1) (VNL P t)
  · left; exact h
  · right
    push Not at h
    obtain ⟨t0, ht01, ht02, hnot⟩ := h
    have hne : ((Finset.Icc 2 (m + 1)).filter (fun s => ¬ OutTri (VNL P (m + 2)) (VNL P 0) (VNL P 1) (VNL P s))).Nonempty :=
      ⟨t0, by simp [ht01, ht02, hnot]⟩
    obtain ⟨t, ht, hmaxt⟩ := Finset.exists_max_image _ (fun s => oriP (VNL P 1) (VNL P (m + 2)) (VNL P s)) hne
    simp only [Finset.mem_filter, Finset.mem_Icc] at ht
    refine ⟨t, ⟨hm, hA, ht.1.1, ht.1.2, ht.2, fun s hs1 hs2 => ?_⟩⟩
    by_cases hs : OutTri (VNL P (m + 2)) (VNL P 0) (VNL P 1) (VNL P s)
    · left; exact hs
    · right
      exact hmaxt s (by simp [hs1, hs2, hs])

/-- rotation of a loop -/
def rotLoop {n : ℕ} [NeZero n] (P : SimpleLoop n) (s : Fin n) : SimpleLoop n where
  v := fun i => P.v (i + s)
  three_le := P.three_le
  nonadj := by
    intro i j h1 h2 h3
    have := P.nonadj (i + s) (j + s)
      (fun h => h1 (add_right_cancel h))
      (fun h => h2 (add_right_cancel (by rw [h]; abel)))
      (fun h => h3 (add_right_cancel (by rw [← h]; abel)))
    simpa [add_right_comm] using this
  adj := by
    intro i
    have := P.adj (i + s)
    simpa [add_right_comm, add_assoc] using this

theorem parF_rot {n : ℕ} [NeZero n] (P : SimpleLoop n) (s : Fin n) (x : Plane) : parF (rotLoop P s).v x = parF P.v x := by
  unfold parF
  show ∑ i : Fin n, crossc (P.v (i + s)) (P.v (i + 1 + s)) x = ∑ i : Fin n, crossc (P.v i) (P.v (i + 1)) x
  rw [← Equiv.sum_comp (Equiv.addRight s) (fun i => crossc (P.v i) (P.v (i + 1)) x)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [add_right_comm]

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.ear_or_split
#print axioms Erdos634.Draft.LaczFormal4E.parF_rot
