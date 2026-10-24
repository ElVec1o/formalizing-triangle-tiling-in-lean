-- Draft/LaczDCG19T4N4.lean -- DCG 19 Thm 4, true-vertex form (step 4): deleting the last vertex of a simple loop on `j + 4` vertices when it lies on the chord of its neighbours
--   gives a simple loop on `j + 3` vertices (`delLast`).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczDCG19T4N3

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4
open Fin.NatCast

namespace Erdos634.Draft.LaczFormal4E

variable {j : ℕ}

theorem cs_add_one (i : Fin (j + 3)) (h : i ≠ Fin.last (j + 2)) : (i.castSucc : Fin (j + 4)) + 1 = (i + 1).castSucc := by
  have hl : i < Fin.last (j + 2) := lt_of_le_of_ne (Fin.le_last i) h
  apply Fin.ext
  rw [Fin.val_add_one_of_lt (Fin.castSucc_lt_last i |>.trans_le le_rfl), Fin.coe_castSucc, Fin.coe_castSucc, Fin.val_add_one_of_lt hl]

theorem cs_last_add_one : ((Fin.last (j + 2)).castSucc : Fin (j + 4)) + 1 = Fin.last (j + 3) := by
  apply Fin.ext
  rw [Fin.val_add_one_of_lt (Fin.castSucc_lt_last _)]; simp

theorem last_add_one' : (Fin.last (j + 2) : Fin (j + 3)) + 1 = 0 := Fin.last_add_one _

theorem last_add_one'' : (Fin.last (j + 3) : Fin (j + 4)) + 1 = 0 := Fin.last_add_one _

theorem cs_ne_last (i : Fin (j + 3)) : (i.castSucc : Fin (j + 4)) ≠ Fin.last (j + 3) := (Fin.castSucc_lt_last i).ne

theorem cs_ne_zero (i : Fin (j + 3)) (h : i ≠ 0) : (i.castSucc : Fin (j + 4)) ≠ 0 := by
  intro h'; apply h; apply Fin.ext
  have := congrArg Fin.val h'; simpa using this

theorem edge_ne_last (P : SimpleLoop (j + 4)) (i : Fin (j + 3)) (h : i ≠ Fin.last (j + 2)) :
    segment ℝ (P.v i.castSucc) (P.v (i + 1).castSucc) = segment ℝ (P.v i.castSucc) (P.v (i.castSucc + 1)) := by
  rw [cs_add_one i h]

theorem edge_last (P : SimpleLoop (j + 4)) :
    segment ℝ (P.v (Fin.last (j + 2)).castSucc) (P.v (Fin.last (j + 2) + 1).castSucc) = segment ℝ (P.v (Fin.last (j + 2)).castSucc) (P.v 0) := by
  rw [last_add_one']; simp

theorem disj_last (P : SimpleLoop (j + 4))
    (hB : P.v (Fin.last (j + 3)) ∈ segment ℝ (P.v (Fin.last (j + 2)).castSucc) (P.v 0))
    (i : Fin (j + 3)) (h1 : i ≠ Fin.last (j + 2)) (h2 : i ≠ 0) (h3 : i + 1 ≠ Fin.last (j + 2)) :
    Disjoint (segment ℝ (P.v (Fin.last (j + 2)).castSucc) (P.v 0)) (segment ℝ (P.v i.castSucc) (P.v (i.castSucc + 1))) := by
  refine Disjoint.mono_left (seg_split _ _ _ hB) (Set.disjoint_union_left.2 ⟨?_, ?_⟩)
  · have := P.nonadj (Fin.last (j + 2)).castSucc i.castSucc
      (fun h => h1 (Fin.castSucc_injective _ h))
      (by rw [cs_last_add_one]; exact cs_ne_last i)
      (by rw [cs_add_one i h1]; exact fun h => h3 (Fin.castSucc_injective _ h))
    rwa [cs_last_add_one] at this
  · have := P.nonadj (Fin.last (j + 3)) i.castSucc (cs_ne_last i)
      (by rw [last_add_one'']; exact cs_ne_zero i h2)
      (by rw [cs_add_one i h1]; exact cs_ne_last _)
    rwa [last_add_one''] at this

theorem delLast_nonadj (P : SimpleLoop (j + 4))
    (hB : P.v (Fin.last (j + 3)) ∈ segment ℝ (P.v (Fin.last (j + 2)).castSucc) (P.v 0)) :
    ∀ i k : Fin (j + 3), k ≠ i → k ≠ i + 1 → k + 1 ≠ i →
      Disjoint (segment ℝ (P.v i.castSucc) (P.v (i + 1).castSucc)) (segment ℝ (P.v k.castSucc) (P.v (k + 1).castSucc)) := by
  intro i k h1 h2 h3
  by_cases hi : i = Fin.last (j + 2) <;> by_cases hk : k = Fin.last (j + 2)
  · exact absurd (hk.trans hi.symm) h1
  · subst hi
    rw [edge_last, edge_ne_last P k hk]
    rw [last_add_one'] at h2
    exact disj_last P hB k hk h2 h3
  · subst hk
    rw [edge_last, edge_ne_last P i hi]
    rw [last_add_one'] at h3
    exact (disj_last P hB i hi (Ne.symm h3) (Ne.symm h2)).symm
  · rw [edge_ne_last P i hi, edge_ne_last P k hk]
    refine P.nonadj i.castSucc k.castSucc (fun h => h1 (Fin.castSucc_injective _ h)) ?_ ?_
    · rw [cs_add_one i hi]; exact fun h => h2 (Fin.castSucc_injective _ h)
    · rw [cs_add_one k hk]; exact fun h => h3 (Fin.castSucc_injective _ h)

end Erdos634.Draft.LaczFormal4E
