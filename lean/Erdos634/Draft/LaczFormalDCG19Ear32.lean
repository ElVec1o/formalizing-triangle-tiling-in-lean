-- Draft/LaczFormalDCG19Ear32.lean -- STEP G3c: the chord [u,w] against the P-edges (for SimpleLoop on Fin (m+3), ear (v_{m+2}, v_0, v_1)):
--   `chord_dis` (middle edges miss the chord), `chord_last` (e_{m+1} meets it only at u), `chord_first` (e_1 meets it only at w).  All from `chord_meet` + `edge_factsL`.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear31
import Erdos634.Draft.LaczFormalDCG19Ear29

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4
open Fin.NatCast

namespace Erdos634.Draft.LaczFormal4E

theorem outTri_ne (u v w x : Plane) (hA : 0 < oriP u v w) (h : OutTri u v w x) : x ≠ u ∧ x ≠ w := by
  have vu2 : oriP v w u = oriP u v w := oriP_cyc _ _ _
  constructor
  · intro h'; subst h'; rcases h with h | h | h
    · rw [oriP_self_left] at h; exact lt_irrefl _ h
    · linarith
    · rw [oriP_self_right] at h; exact lt_irrefl _ h
  · intro h'; subst h'; rcases h with h | h | h
    · linarith
    · rw [oriP_self_right] at h; exact lt_irrefl _ h
    · rw [oriP_self_left] at h; exact lt_irrefl _ h

theorem chord_dis {m : ℕ} (P : SimpleLoop (m + 3)) (hA : 0 < oriP (VNL P (m + 2)) (VNL P 0) (VNL P 1))
    (hempty : ∀ t : ℕ, 2 ≤ t → t ≤ m + 1 → OutTri (VNL P (m + 2)) (VNL P 0) (VNL P 1) (VNL P t))
    (a : ℕ) (h1 : 2 ≤ a) (h2 : a ≤ m) :
    Disjoint (segment ℝ (VNL P a) (VNL P (a + 1))) (segment ℝ (VNL P (m + 2)) (VNL P 1)) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  have hf := edge_factsL P a (by omega) (by omega)
  have hp := hempty a h1 (by omega)
  have hr := hempty (a + 1) (by omega) (by omega)
  have := chord_meet _ _ _ _ _ z hA (Or.inr hp) (Or.inr hr) (fun h => (outTri_ne _ _ _ _ hA hp).2 h.1) hf.1 hf.2.1 hf.2.2.1 hf.2.2.2 hz1 hz2
  rcases this with ⟨h, _⟩ | ⟨h, _⟩
  · exact (outTri_ne _ _ _ _ hA hp).2 h
  · exact (outTri_ne _ _ _ _ hA hr).1 h

theorem chord_last {m : ℕ} (P : SimpleLoop (m + 3)) (hm : 1 ≤ m) (hA : 0 < oriP (VNL P (m + 2)) (VNL P 0) (VNL P 1))
    (hempty : ∀ t : ℕ, 2 ≤ t → t ≤ m + 1 → OutTri (VNL P (m + 2)) (VNL P 0) (VNL P 1) (VNL P t)) :
    segment ℝ (VNL P (m + 1)) (VNL P (m + 2)) ∩ segment ℝ (VNL P (m + 2)) (VNL P 1) = {VNL P (m + 2)} := by
  have hf := edge_factsL P (m + 1) (by omega) (by omega)
  have hp := hempty (m + 1) (by omega) (by omega)
  ext z; constructor
  · rintro ⟨hz1, hz2⟩
    have := chord_meet _ _ _ _ _ z hA (Or.inr hp) (Or.inl rfl) (fun h => (outTri_ne _ _ _ _ hA hp).2 h.1) hf.1 hf.2.1 hf.2.2.1 hf.2.2.2 hz1 hz2
    rcases this with ⟨h, _⟩ | ⟨_, h⟩
    · exact absurd h ((outTri_ne _ _ _ _ hA hp).2)
    · exact h
  · intro hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩

theorem chord_first {m : ℕ} (P : SimpleLoop (m + 3)) (hm : 1 ≤ m) (hA : 0 < oriP (VNL P (m + 2)) (VNL P 0) (VNL P 1))
    (hempty : ∀ t : ℕ, 2 ≤ t → t ≤ m + 1 → OutTri (VNL P (m + 2)) (VNL P 0) (VNL P 1) (VNL P t)) :
    segment ℝ (VNL P (m + 2)) (VNL P 1) ∩ segment ℝ (VNL P 1) (VNL P 2) = {VNL P 1} := by
  have hf := edge_factsL P 1 (by omega) (by omega)
  have hr := hempty 2 (by omega) (by omega)
  ext z; constructor
  · rintro ⟨hz2, hz1⟩
    have := chord_meet _ _ _ _ _ z hA (Or.inl rfl) (Or.inr hr) (fun h => (outTri_ne _ _ _ _ hA hr).1 h.2) hf.1 hf.2.1 hf.2.2.1 hf.2.2.2 hz1 hz2
    rcases this with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact absurd h ((outTri_ne _ _ _ _ hA hr).1)
  · intro hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.chord_dis
#print axioms Erdos634.Draft.LaczFormal4E.chord_last
#print axioms Erdos634.Draft.LaczFormal4E.chord_first
