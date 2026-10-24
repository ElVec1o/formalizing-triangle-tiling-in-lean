-- Draft/LaczDCG19T4N5.lean -- DCG 19 Thm 4, true-vertex form (step 5): `delLast`: deleting a last vertex lying on the chord of its neighbours gives a SimpleLoop on one vertex fewer.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczDCG19T4N4

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4
open Fin.NatCast

namespace Erdos634.Draft.LaczFormal4E

variable {j : ℕ}

theorem add_two_eq {n : ℕ} [NeZero n] (y : Fin n) : y + 2 = y + 1 + 1 := by rw [add_assoc, one_add_one_eq_two]

theorem delLast_adj (P : SimpleLoop (j + 4))
    (hB : P.v (Fin.last (j + 3)) ∈ segment ℝ (P.v (Fin.last (j + 2)).castSucc) (P.v 0)) :
    ∀ i : Fin (j + 3), segment ℝ (P.v i.castSucc) (P.v (i + 1).castSucc) ∩ segment ℝ (P.v (i + 1).castSucc) (P.v (i + 2).castSucc) = {P.v (i + 1).castSucc} := by
  intro i
  rw [add_two_eq i]
  have hL0 : (Fin.last (j + 3) : Fin (j + 4)) ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp at this
  by_cases hi : i = Fin.last (j + 2)
  · subst hi
    rw [last_add_one', Fin.castSucc_zero]
    have h01 : (0 : Fin (j + 3)) ≠ Fin.last (j + 2) := by
      intro h; have := congrArg Fin.val h; simp at this
    have e0 : (0 + 1 : Fin (j + 3)).castSucc = (0 : Fin (j + 4)) + 1 := by
      have := cs_add_one (0 : Fin (j + 3)) h01
      rw [Fin.castSucc_zero] at this; exact this.symm
    rw [e0]
    have hA := P.adj (Fin.last (j + 3))
    rw [add_two_eq, last_add_one''] at hA
    ext x; constructor
    · rintro ⟨hx1, hx2⟩
      rcases seg_split _ _ _ hB hx1 with h | h
      · exfalso
        have hd := P.nonadj (Fin.last (j + 2)).castSucc 0
          (Ne.symm (cs_ne_zero _ (by intro h; have := congrArg Fin.val h; simp at this)))
          (by rw [cs_last_add_one]; exact hL0.symm)
          (by intro h; have := congrArg Fin.val h; simp at this)
        rw [cs_last_add_one] at hd
        exact Set.disjoint_left.mp hd h hx2
      · rw [← hA]; exact ⟨h, hx2⟩
    · intro hx
      rw [Set.mem_singleton_iff] at hx; subst hx
      exact ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
  · by_cases hb : i + 1 = Fin.last (j + 2)
    · have hcs : (i.castSucc : Fin (j + 4)) + 1 = (Fin.last (j + 2)).castSucc := by rw [cs_add_one i hi, hb]
      have hi0 : i ≠ 0 := by
        intro h; subst h
        have := congrArg Fin.val hb; simp at this
      rw [hb, last_add_one', Fin.castSucc_zero]
      have hA := P.adj i.castSucc
      rw [add_two_eq, hcs, cs_last_add_one] at hA
      ext x; constructor
      · rintro ⟨hx1, hx2⟩
        rcases seg_split _ _ _ hB hx2 with h | h
        · rw [← hA]; exact ⟨hx1, h⟩
        · exfalso
          have hd := P.nonadj i.castSucc (Fin.last (j + 3))
            (cs_ne_last i).symm
            (by rw [hcs]; exact (cs_ne_last _).symm)
            (by rw [last_add_one'']; exact (cs_ne_zero i hi0).symm)
          rw [hcs, last_add_one''] at hd
          exact Set.disjoint_left.mp hd hx1 h
      · intro hx
        rw [Set.mem_singleton_iff] at hx; subst hx
        exact ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
    · rw [← cs_add_one (i + 1) hb, ← cs_add_one i hi]
      have := P.adj i.castSucc
      rwa [add_two_eq] at this

/-- Deleting the last vertex when it lies on the chord of its two neighbours. -/
def delLast (P : SimpleLoop (j + 4))
    (hB : P.v (Fin.last (j + 3)) ∈ segment ℝ (P.v (Fin.last (j + 2)).castSucc) (P.v 0)) : SimpleLoop (j + 3) where
  v := fun i => P.v i.castSucc
  three_le := by omega
  nonadj := delLast_nonadj P hB
  adj := delLast_adj P hB

theorem delLast_v (P : SimpleLoop (j + 4))
    (hB : P.v (Fin.last (j + 3)) ∈ segment ℝ (P.v (Fin.last (j + 2)).castSucc) (P.v 0)) (i : Fin (j + 3)) :
    (delLast P hB).v i = P.v i.castSucc := rfl

end Erdos634.Draft.LaczFormal4E
