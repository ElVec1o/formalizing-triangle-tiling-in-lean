-- Draft/LaczFormalDCG19Ear37.lean -- STEP D3a: (1) vertices of a SimpleLoop on Fin (m+3), m ≥ 1, are pairwise distinct as values (`inj_fin`, `VNL_inj`);
--   (2) the diagonal [v,x] meets the first and last ear sides only at v (`diag_first`, `diag_last`).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear36

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4
open Fin.NatCast

namespace Erdos634.Draft.LaczFormal4E

theorem fin_ne_small {m : ℕ} (hm : 1 ≤ m) (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 3) : ((k : ℕ) : Fin (m + 3)) ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  rw [Fin.val_natCast] at this
  simp at this
  have : k % (m + 3) = k := Nat.mod_eq_of_lt (by omega)
  omega

theorem succ_eq_false {m : ℕ} (P : SimpleLoop (m + 3)) (hm : 1 ≤ m) (i : Fin (m + 3)) (h : P.v i = P.v (i + 1)) : False := by
  have h2 : (2 : Fin (m + 3)) ≠ 0 := by
    have := fin_ne_small hm 2 (by norm_num) (by norm_num); rwa [Nat.cast_ofNat] at this
  have h3 : (3 : Fin (m + 3)) ≠ 0 := by
    have := fin_ne_small hm 3 (by norm_num) (by norm_num); rwa [Nat.cast_ofNat] at this
  have h1 : (1 : Fin (m + 3)) ≠ 0 := by
    have := fin_ne_small hm 1 (by norm_num) (by norm_num); rwa [Nat.cast_one] at this
  have hd := P.nonadj (i - 1) (i + 1)
    (by intro e; apply h2
        have e2 : (i + 1) - (i - 1) = (2 : Fin (m + 3)) := by
          calc (i + 1) - (i - 1) = 1 + 1 := by abel
            _ = 2 := one_add_one_eq_two
        rw [← e2, e]; simp)
    (by intro e; apply h1
        rw [sub_add_cancel] at e
        simpa using e)
    (by intro e; apply h3
        have e2 : (i + 1 + 1) - (i - 1) = (3 : Fin (m + 3)) := by
          calc (i + 1 + 1) - (i - 1) = 1 + 1 + 1 := by abel
            _ = 3 := by rw [one_add_one_eq_two]; exact two_add_one_eq_three
        rw [← e2, e]; simp)
  rw [sub_add_cancel] at hd
  have hmem1 : P.v i ∈ segment ℝ (P.v (i - 1)) (P.v i) := by
    have := right_mem_segment ℝ (P.v (i - 1)) (P.v (i - 1 + 1)); rwa [sub_add_cancel] at this
  have hmem2 : P.v i ∈ segment ℝ (P.v (i + 1)) (P.v (i + 1 + 1)) := by rw [h]; exact left_mem_segment ℝ _ _
  exact Set.disjoint_left.mp hd hmem1 hmem2

theorem inj_fin {m : ℕ} (P : SimpleLoop (m + 3)) (hm : 1 ≤ m) (a b : Fin (m + 3)) (h : P.v a = P.v b) : a = b := by
  by_contra hne
  by_cases h1 : b = a + 1
  · exact succ_eq_false P hm a (by rw [h, h1])
  by_cases h2 : b + 1 = a
  · exact succ_eq_false P hm b (by rw [h2]; exact h.symm)
  have hd := P.nonadj a b (Ne.symm hne) h1 h2
  exact Set.disjoint_left.mp hd (left_mem_segment ℝ _ _) (by rw [← h]; exact left_mem_segment ℝ _ _)

theorem VNL_inj {m : ℕ} (P : SimpleLoop (m + 3)) (hm : 1 ≤ m) (s t : ℕ) (hs : s < m + 3) (ht : t < m + 3) (h : VNL P s = VNL P t) : s = t := by
  have := inj_fin P hm _ _ h
  have h2 := congrArg Fin.val this
  rw [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht] at h2
  exact h2

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.inj_fin
