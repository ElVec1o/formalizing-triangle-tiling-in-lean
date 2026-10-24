-- Draft/LaczFormalDCG19Ear63.lean -- STEP E6a (edge sets of the ear cut): edgeSetP P ⊆ edgeSetP Q ∪ closedTri and edgeSetP Q ⊆ edgeSetP P ∪ closedTri (Q = cutLoop), and closedTri is closed, convex, contains its sides and chord.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear62
import Erdos634.Draft.LaczFormalDCG19Ear33

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection
open Erdos634.Draft.LaczFormal4
open Fin.NatCast
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)

namespace Erdos634.Draft.LaczFormal4E

theorem isClosed_closedTri (u v w : Plane) : IsClosed (closedTri u v w) := by
  have : closedTri u v w = {x | 0 ≤ oriP u v x} ∩ {x | 0 ≤ oriP v w x} ∩ {x | 0 ≤ oriP w u x} := by
    ext x; simp [closedTri, and_assoc]
  rw [this]
  exact ((isClosed_le continuous_const (continuous_oriP u v)).inter (isClosed_le continuous_const (continuous_oriP v w))).inter
    (isClosed_le continuous_const (continuous_oriP w u))

theorem mem_closedTri_vertices (u v w : Plane) (hA : 0 < oriP u v w) : u ∈ closedTri u v w ∧ v ∈ closedTri u v w ∧ w ∈ closedTri u v w := by
  have c1 : oriP v w u = oriP u v w := oriP_cyc _ _ _
  have c2 : oriP w u v = oriP u v w := by rw [oriP_cyc, oriP_cyc]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> simp [oriP_self_left, oriP_self_right, c1, c2, hA.le]

theorem seg_sub_closedTri (u v w a b : Plane) (ha : a ∈ closedTri u v w) (hb : b ∈ closedTri u v w) : segment ℝ a b ⊆ closedTri u v w :=
  (closedTri_convex u v w).segment_subset ha hb

theorem edgeP_sub {m : ℕ} (P : SimpleLoop (m + 3)) (hA : 0 < oriP (VNL P (m + 2)) (VNL P 0) (VNL P 1)) :
    edgeSetP P.v ⊆ edgeSetP (fun j : Fin (m + 2) => P.v j.succ) ∪ closedTri (VNL P (m + 2)) (VNL P 0) (VNL P 1) := by
  obtain ⟨hu, hv, hw⟩ := mem_closedTri_vertices _ _ _ hA
  intro z hz
  obtain ⟨i, hzi⟩ := Set.mem_iUnion.mp hz
  have hi := i.isLt
  have e0 : VNL P 0 = P.v 0 := VN_zeroL P
  by_cases h0 : i.val = 0
  · right
    have : i = 0 := Fin.ext h0
    subst this
    rw [zero_add, ← VN_oneL P, ← e0] at hzi
    exact seg_sub_closedTri _ _ _ _ _ hv hw hzi
  by_cases hl : i.val = m + 2
  · right
    have : i = ((m + 2 : ℕ) : Fin (m + 3)) := Fin.ext (by rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]; exact hl)
    subst this
    have h1 : ((m + 2 : ℕ) : Fin (m + 3)) + 1 = 0 := by
      rw [← Nat.cast_succ]; exact Fin.natCast_self (m + 3)
    rw [h1] at hzi
    have e3 : P.v ((m + 2 : ℕ) : Fin (m + 3)) = VNL P (m + 2) := rfl
    rw [e3, ← e0] at hzi
    exact seg_sub_closedTri _ _ _ _ _ hu hv hzi
  · left
    -- Q-edge j with j.val = i.val - 1
    obtain ⟨j, hj⟩ : ∃ j : Fin (m + 2), j.val = i.val - 1 := ⟨⟨i.val - 1, by omega⟩, rfl⟩
    rcases QedgeL P j with ⟨hj1, _, _⟩ | ⟨hj1, e1, e2⟩
    · omega
    · refine Set.mem_iUnion.mpr ⟨j, ?_⟩
      have hi' : i = ((j.val + 1 : ℕ) : Fin (m + 3)) := Fin.ext (by rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega)
      have eq1 : P.v j.succ = P.v i := by rw [e1, hi']; rfl
      have eq2 : P.v (j + 1).succ = P.v (i + 1) := by
        rw [e2, hi', ← Nat.cast_succ]; rfl
      show z ∈ segment ℝ (P.v j.succ) (P.v (j + 1).succ)
      rw [eq1, eq2]; exact hzi

end Erdos634.Draft.LaczFormal4E
