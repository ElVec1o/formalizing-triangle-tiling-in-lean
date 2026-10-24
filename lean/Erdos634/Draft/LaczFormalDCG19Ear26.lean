-- Draft/LaczFormalDCG19Ear26.lean -- STEP G1/G2 (incidence facts): `edge_factsL` for the edges e_i = [v_i, v_{i+1}], 1 ≤ i ≤ m+1, against the ear sides e_{m+2} = [u,v] and e_0 = [v,w]
--   (u = v_{m+2}, v = v_0, w = v_1), from `nonadj`/`adj` of a SimpleLoop.  These are the four hypotheses of `seg_miss_openTri`.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear25

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4
open Fin.NatCast

namespace Erdos634.Draft.LaczFormal4E

theorem dis_lastL {m : ℕ} (P : SimpleLoop (m + 3)) (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ m) :
    Disjoint (segment ℝ (VNL P i) (VNL P (i + 1))) (segment ℝ (VNL P (m + 2)) (VNL P 0)) := by
  have := disj_edgesL P i (m + 2) (by omega) (by omega) (by omega)
    (by rw [Nat.mod_eq_of_lt (by omega)]; omega) (by rw [show m + 2 + 1 = m + 3 from rfl, Nat.mod_self]; omega)
  rwa [show m + 2 + 1 = m + 3 from rfl, VN_wrapL, ← VN_zeroL] at this

theorem dis_firstL {m : ℕ} (P : SimpleLoop (m + 3)) (i : ℕ) (h1 : 2 ≤ i) (h2 : i ≤ m + 1) :
    Disjoint (segment ℝ (VNL P i) (VNL P (i + 1))) (segment ℝ (VNL P 0) (VNL P 1)) := by
  have := disj_edgesL P i 0 (by omega) (by omega) (by omega)
    (by rw [Nat.mod_eq_of_lt (by omega)]; omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  simpa using this

theorem adj_firstL {m : ℕ} (P : SimpleLoop (m + 3)) :
    segment ℝ (VNL P 0) (VNL P 1) ∩ segment ℝ (VNL P 1) (VNL P 2) = {VNL P 1} := by
  simpa using adj_edgesL P 0

theorem adj_lastL {m : ℕ} (P : SimpleLoop (m + 3)) :
    segment ℝ (VNL P (m + 1)) (VNL P (m + 2)) ∩ segment ℝ (VNL P (m + 2)) (VNL P 0) = {VNL P (m + 2)} := by
  have := adj_edgesL P (m + 1)
  rwa [show m + 1 + 1 = m + 2 from rfl, show m + 1 + 2 = m + 3 from rfl, VN_wrapL, ← VN_zeroL] at this

theorem edge_factsL {m : ℕ} (P : SimpleLoop (m + 3)) (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ m + 1) :
    (VNL P (m + 2) ∈ segment ℝ (VNL P i) (VNL P (i + 1)) → VNL P i = VNL P (m + 2) ∨ VNL P (i + 1) = VNL P (m + 2)) ∧
    (VNL P 1 ∈ segment ℝ (VNL P i) (VNL P (i + 1)) → VNL P i = VNL P 1 ∨ VNL P (i + 1) = VNL P 1) ∧
    (∀ z ∈ segment ℝ (VNL P i) (VNL P (i + 1)), z ∈ segment ℝ (VNL P (m + 2)) (VNL P 0) → z = VNL P (m + 2)) ∧
    (∀ z ∈ segment ℝ (VNL P i) (VNL P (i + 1)), z ∈ segment ℝ (VNL P 0) (VNL P 1) → z = VNL P 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    by_cases hi : i ≤ m
    · exfalso; exact Set.disjoint_left.mp (dis_lastL P i h1 hi) h (left_mem_segment ℝ _ _)
    · right; have : i = m + 1 := by omega
      subst this; rfl
  · intro h
    by_cases hi : 2 ≤ i
    · exfalso; exact Set.disjoint_left.mp (dis_firstL P i hi h2) h (right_mem_segment ℝ _ _)
    · left; have : i = 1 := by omega
      subst this; rfl
  · intro z hz hz'
    by_cases hi : i ≤ m
    · exfalso; exact Set.disjoint_left.mp (dis_lastL P i h1 hi) hz hz'
    · have : i = m + 1 := by omega
      subst this
      have := adj_lastL P
      have hzz : z ∈ segment ℝ (VNL P (m + 1)) (VNL P (m + 2)) ∩ segment ℝ (VNL P (m + 2)) (VNL P 0) := ⟨hz, hz'⟩
      rw [this] at hzz; exact hzz
  · intro z hz hz'
    by_cases hi : 2 ≤ i
    · exfalso; exact Set.disjoint_left.mp (dis_firstL P i hi h2) hz hz'
    · have : i = 1 := by omega
      subst this
      have := adj_firstL P
      have hzz : z ∈ segment ℝ (VNL P 0) (VNL P 1) ∩ segment ℝ (VNL P 1) (VNL P 2) := ⟨hz', hz⟩
      rw [this] at hzz; exact hzz

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.edge_facts
