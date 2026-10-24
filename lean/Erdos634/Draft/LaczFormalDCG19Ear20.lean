-- Draft/LaczFormalDCG19Ear20.lean -- STEP G1/G2 (incidence facts): `edge_facts` for the edges e_i = [v_i, v_{i+1}], 1 ≤ i ≤ m+1, against the ear sides e_{m+2} = [u,v] and e_0 = [v,w]
--   (u = v_{m+2}, v = v_0, w = v_1), from `nonadj`/`adj` of a SimplePoly.  These are the four hypotheses of `seg_miss_openTri`.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear19

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4
open Fin.NatCast

namespace Erdos634.Draft.LaczFormal4E

theorem dis_last {m : ℕ} (P : SimplePoly (m + 3)) (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ m) :
    Disjoint (segment ℝ (VN P i) (VN P (i + 1))) (segment ℝ (VN P (m + 2)) (VN P 0)) := by
  have := disj_edges P i (m + 2) (by omega) (by omega) (by omega)
    (by rw [Nat.mod_eq_of_lt (by omega)]; omega) (by rw [show m + 2 + 1 = m + 3 from rfl, Nat.mod_self]; omega)
  rwa [show m + 2 + 1 = m + 3 from rfl, VN_wrap, ← VN_zero] at this

theorem dis_first {m : ℕ} (P : SimplePoly (m + 3)) (i : ℕ) (h1 : 2 ≤ i) (h2 : i ≤ m + 1) :
    Disjoint (segment ℝ (VN P i) (VN P (i + 1))) (segment ℝ (VN P 0) (VN P 1)) := by
  have := disj_edges P i 0 (by omega) (by omega) (by omega)
    (by rw [Nat.mod_eq_of_lt (by omega)]; omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  simpa using this

theorem adj_first {m : ℕ} (P : SimplePoly (m + 3)) :
    segment ℝ (VN P 0) (VN P 1) ∩ segment ℝ (VN P 1) (VN P 2) = {VN P 1} := by
  simpa using adj_edges P 0

theorem adj_last {m : ℕ} (P : SimplePoly (m + 3)) :
    segment ℝ (VN P (m + 1)) (VN P (m + 2)) ∩ segment ℝ (VN P (m + 2)) (VN P 0) = {VN P (m + 2)} := by
  have := adj_edges P (m + 1)
  rwa [show m + 1 + 1 = m + 2 from rfl, show m + 1 + 2 = m + 3 from rfl, VN_wrap, ← VN_zero] at this

theorem edge_facts {m : ℕ} (P : SimplePoly (m + 3)) (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ m + 1) :
    (VN P (m + 2) ∈ segment ℝ (VN P i) (VN P (i + 1)) → VN P i = VN P (m + 2) ∨ VN P (i + 1) = VN P (m + 2)) ∧
    (VN P 1 ∈ segment ℝ (VN P i) (VN P (i + 1)) → VN P i = VN P 1 ∨ VN P (i + 1) = VN P 1) ∧
    (∀ z ∈ segment ℝ (VN P i) (VN P (i + 1)), z ∈ segment ℝ (VN P (m + 2)) (VN P 0) → z = VN P (m + 2)) ∧
    (∀ z ∈ segment ℝ (VN P i) (VN P (i + 1)), z ∈ segment ℝ (VN P 0) (VN P 1) → z = VN P 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    by_cases hi : i ≤ m
    · exfalso; exact Set.disjoint_left.mp (dis_last P i h1 hi) h (left_mem_segment ℝ _ _)
    · right; have : i = m + 1 := by omega
      subst this; rfl
  · intro h
    by_cases hi : 2 ≤ i
    · exfalso; exact Set.disjoint_left.mp (dis_first P i hi h2) h (right_mem_segment ℝ _ _)
    · left; have : i = 1 := by omega
      subst this; rfl
  · intro z hz hz'
    by_cases hi : i ≤ m
    · exfalso; exact Set.disjoint_left.mp (dis_last P i h1 hi) hz hz'
    · have : i = m + 1 := by omega
      subst this
      have := adj_last P
      have hzz : z ∈ segment ℝ (VN P (m + 1)) (VN P (m + 2)) ∩ segment ℝ (VN P (m + 2)) (VN P 0) := ⟨hz, hz'⟩
      rw [this] at hzz; exact hzz
  · intro z hz hz'
    by_cases hi : 2 ≤ i
    · exfalso; exact Set.disjoint_left.mp (dis_first P i hi h2) hz hz'
    · have : i = 1 := by omega
      subst this
      have := adj_first P
      have hzz : z ∈ segment ℝ (VN P 0) (VN P 1) ∩ segment ℝ (VN P 1) (VN P 2) := ⟨hz', hz⟩
      rw [this] at hzz; exact hzz

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.edge_facts
