-- Draft/LaczDCG19T4N10.lean -- DCG 19 Thm 4, TRUE-VERTEX FORM (step 10, headline): for every simple loop P (injective vertex map) with n_true true (non-straight) vertices,
--   3 <= n_true, TriplesR (loopRegion P) is finite and ncard <= (144*121^4 + 2101^4) * n_true^6.  Route (B): delete the straight vertices one at a time
--   (rotation + `delLast`, region unchanged), then apply `thm4_simple_polygon_final` to the loop with no straight vertex.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczDCG19T4N9

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4
open Fin.NatCast

namespace Erdos634.Draft.LaczFormal4E

variable {j : ℕ}

theorem reduce_one (P : SimpleLoop (j + 4)) (hinj : Function.Injective P.v) (i : Fin (j + 4)) (hi : ¬ isTrue P i) :
    ∃ Q : SimpleLoop (j + 3), Function.Injective Q.v ∧ nTrue Q = nTrue P ∧ loopRegion Q = loopRegion P := by
  have hRinj : Function.Injective (rotLoop P (i - Fin.last (j + 3))).v := fun a b h => add_right_cancel (hinj h)
  have hs : ¬ isTrue (rotLoop P (i - Fin.last (j + 3))) (Fin.last (j + 3)) := by
    rw [isTrue_rot]
    have : Fin.last (j + 3) + (i - Fin.last (j + 3)) = i := by abel
    rw [this]; exact hi
  have hB := straight_between_last _ hRinj hs
  refine ⟨delLast _ hB, fun a b h => Fin.castSucc_injective _ (hRinj h), ?_, ?_⟩
  · rw [nTrue_delLast _ hRinj hB hs, nTrue_rot]
  · rw [loopRegion_delLast, loopRegion_rot]

theorem reduce_all : ∀ (k : ℕ) [NeZero k] (P : SimpleLoop k), Function.Injective P.v →
    ∃ (k' : ℕ) (_ : NeZero k') (P' : SimpleLoop k'), Function.Injective P'.v ∧ k' = nTrue P' ∧ nTrue P' = nTrue P ∧ loopRegion P' = loopRegion P := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro _ P hinj
    by_cases hall : ∀ i, isTrue P i
    · refine ⟨k, inferInstance, P, hinj, ?_, rfl, rfl⟩
      unfold nTrue
      have : (Finset.univ.filter (fun i : Fin k => isTrue P i)) = Finset.univ := Finset.filter_true_of_mem (fun i _ => hall i)
      rw [this]; simp
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      have h3 := P.three_le
      rcases (show k = 3 ∨ 4 ≤ k by omega) with h | h
      · subst h
        exact absurd (no_straight_three P hinj i) hi
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
        obtain ⟨Q, hQinj, hQn, hQr⟩ := reduce_one P hinj i hi
        obtain ⟨k', hk', P', h1, h2, h3, h4⟩ := ih (j + 3) (by omega) Q hQinj
        exact ⟨k', hk', P', h1, h2, h3.trans hQn, h4.trans hQr⟩

/-- DCG 19 (1998), Theorem 4, with `n` the number of TRUE vertices of the simple polygon. -/
theorem thm4_true_vertices {k : ℕ} [NeZero k] (P : SimpleLoop k) (hinj : Function.Injective P.v) :
    3 ≤ nTrue P ∧ (TriplesR (loopRegion P)).Finite ∧ (TriplesR (loopRegion P)).ncard ≤ (144 * 121 ^ 4 + 2101 ^ 4) * (nTrue P) ^ 6 := by
  obtain ⟨k', hk', P', h1, h2, h3, h4⟩ := reduce_all k P hinj
  have hk3 : 3 ≤ k' := P'.three_le
  have := thm4_simple_polygon_final hk3 P' h1
  rw [h4] at this
  rw [h2, h3] at hk3
  rw [h2, h3] at this
  exact ⟨hk3, this⟩

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.thm4_true_vertices
