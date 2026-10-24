-- Draft/LaczDCG19T4N9.lean -- DCG 19 Thm 4, true-vertex form (step 9): `nTrue (delLast P) = nTrue P` when the deleted vertex is straight; a straight vertex lies on its chord (`straight_between`);
--   rotation moves any vertex to the last place; a 3-vertex simple loop has no straight vertex.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczDCG19T4N8

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4
open Fin.NatCast

namespace Erdos634.Draft.LaczFormal4E

variable {j : ℕ}

theorem isTrue_rot {n : ℕ} [NeZero n] (P : SimpleLoop n) (s i : Fin n) : isTrue (rotLoop P s) i ↔ isTrue P (i + s) := by
  unfold isTrue
  have e1 : i - 1 + s = i + s - 1 := by abel
  have e2 : i + 1 + s = i + s + 1 := by abel
  show oriP (P.v (i - 1 + s)) (P.v (i + s)) (P.v (i + 1 + s)) ≠ 0 ↔ _
  rw [e1, e2]

theorem nTrue_delLast (P : SimpleLoop (j + 4)) (hinj : Function.Injective P.v)
    (hB : P.v (Fin.last (j + 3)) ∈ segment ℝ (P.v (Fin.last (j + 2)).castSucc) (P.v 0))
    (hs : ¬ isTrue P (Fin.last (j + 3))) : nTrue (delLast P hB) = nTrue P := by
  unfold nTrue
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc (n := j + 3)]
  simp only [hs, if_false, add_zero]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [isTrue_delLast P hinj hB i]

/-- The last vertex, when straight, lies on the chord of its two neighbours. -/
theorem straight_between_last (Q : SimpleLoop (j + 4)) (hinj : Function.Injective Q.v)
    (hs : ¬ isTrue Q (Fin.last (j + 3))) : Q.v (Fin.last (j + 3)) ∈ segment ℝ (Q.v (Fin.last (j + 2)).castSucc) (Q.v 0) := by
  unfold isTrue at hs
  push Not at hs
  have e1 : (Fin.last (j + 3) : Fin (j + 4)) - 1 = (Fin.last (j + 2)).castSucc := by
    rw [sub_eq_iff_eq_add, cs_last_add_one]
  rw [e1, last_add_one''] at hs
  refine between_of_ori _ _ _ hs ?_ ?_ ?_
  · intro h; exact (cs_ne_last _) (hinj h)
  · intro h
    have := hinj h
    have := congrArg Fin.val this
    simp at this
  · have := Q.adj (Fin.last (j + 2)).castSucc
    rwa [add_two_eq, cs_last_add_one, last_add_one''] at this

theorem no_straight_three (Q : SimpleLoop 3) (hinj : Function.Injective Q.v) (i : Fin 3) : isTrue Q i := by
  by_contra hs
  have hR : ¬ isTrue (rotLoop Q (i - 1)) 1 := by
    rw [isTrue_rot]
    have : (1 : Fin 3) + (i - 1) = i := by abel
    rw [this]; exact hs
  set R := rotLoop Q (i - 1) with hRdef
  have hRinj : Function.Injective R.v := fun a b h => by
    have := hinj h
    exact add_right_cancel this
  unfold isTrue at hR
  push Not at hR
  have e0 : (1 : Fin 3) - 1 = 0 := by decide
  have e2 : (1 : Fin 3) + 1 = 2 := by decide
  rw [e0, e2] at hR
  have hA0 := R.adj 0
  have hA2 := R.adj 2
  have f1 : (0 : Fin 3) + 1 = 1 := by decide
  have f2 : (0 : Fin 3) + 2 = 2 := by decide
  have f3 : (2 : Fin 3) + 1 = 0 := by decide
  have f4 : (2 : Fin 3) + 2 = 1 := by decide
  rw [f1, f2] at hA0
  rw [f3, f4] at hA2
  have hb := between_of_ori _ _ _ hR (fun h => absurd (hRinj h) (by decide)) (fun h => absurd (hRinj h) (by decide)) hA0
  have h1 : R.v 1 ∈ segment ℝ (R.v 2) (R.v 0) := by rw [segment_symm]; exact hb
  have h2 : R.v 1 ∈ segment ℝ (R.v 0) (R.v 1) := right_mem_segment ℝ _ _
  have : R.v 1 ∈ segment ℝ (R.v 2) (R.v 0) ∩ segment ℝ (R.v 0) (R.v 1) := ⟨h1, h2⟩
  rw [hA2] at this
  exact absurd (hRinj this) (by decide)

end Erdos634.Draft.LaczFormal4E
