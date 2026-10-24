-- Draft/LaczFormalDCG19Ear68.lean -- STEP E6d: edge sets of the diagonal split.  With e_i = [VNL i, VNL (i+1)] and d = [VNL 0, VNL t]:
--   edgeSetP P = ⋃_{i ≤ m+2} e_i;  edgeSetP P1 = (⋃_{i<t} e_i) ∪ d;  edgeSetP P2 = (⋃_{t ≤ i ≤ m+2} e_i) ∪ d  (as membership equivalences).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear67

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection
open Erdos634.Draft.LaczFormal4
open Fin.NatCast
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)

namespace Erdos634.Draft.LaczFormal4E

theorem seg_P_eq {m : ℕ} (P : SimpleLoop (m + 3)) (i : Fin (m + 3)) :
    segment ℝ (P.v i) (P.v (i + 1)) = segment ℝ (VNL P i.val) (VNL P (i.val + 1)) := by
  have h1 : VNL P i.val = P.v i := by unfold VNL; rw [Fin.cast_val_eq_self]
  have h2 : VNL P (i.val + 1) = P.v (i + 1) := by unfold VNL; rw [Nat.cast_succ, Fin.cast_val_eq_self]
  rw [h1, h2]

theorem edgeP_mem {m : ℕ} (P : SimpleLoop (m + 3)) (z : Plane) :
    z ∈ edgeSetP P.v ↔ ∃ i, i ≤ m + 2 ∧ z ∈ segment ℝ (VNL P i) (VNL P (i + 1)) := by
  constructor
  · intro hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    rw [seg_P_eq] at hi
    exact ⟨i.val, by have := i.isLt; omega, hi⟩
  · rintro ⟨i, hi, hz⟩
    refine Set.mem_iUnion.mpr ⟨⟨i, by omega⟩, ?_⟩
    rw [seg_P_eq]; exact hz

theorem edgeP1_mem {m : ℕ} {P : SimpleLoop (m + 3)} {t : ℕ} (H : SplitHyp P t) (z : Plane) :
    z ∈ edgeSetP (P1 H).v ↔ (∃ i, i < t ∧ z ∈ segment ℝ (VNL P i) (VNL P (i + 1))) ∨ z ∈ segment ℝ (VNL P 0) (VNL P t) := by
  have ht1 := H.ht1
  have ht2 := H.ht2
  have key : ∀ i : Fin (t + 1), segment ℝ ((P1 H).v i) ((P1 H).v (i + 1)) =
      segment ℝ (f1 P t i.val) (f1 P t (i.val + 1)) := by
    intro i
    show segment ℝ (f1 P t i.val) (f1 P t (i + 1).val) = _
    rw [fin_val_add_one (by omega) i, (f1_per P t).map_mod_nat]
  constructor
  · intro hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    rw [key] at hi
    have hit := i.isLt
    by_cases hlt : i.val < t
    · left; refine ⟨i.val, hlt, ?_⟩
      rwa [f1_lt P t i.val (by omega), f1_lt P t (i.val + 1) (by omega)] at hi
    · right
      have : i.val = t := by omega
      rw [this, f1_lt P t t le_rfl, f1_t1, segment_symm] at hi
      exact hi
  · rintro (⟨i, hit, hz⟩ | hz)
    · refine Set.mem_iUnion.mpr ⟨⟨i, by omega⟩, ?_⟩
      rw [key]; show z ∈ segment ℝ (f1 P t i) (f1 P t (i + 1))
      rwa [f1_lt P t i (by omega), f1_lt P t (i + 1) (by omega)]
    · refine Set.mem_iUnion.mpr ⟨⟨t, by omega⟩, ?_⟩
      rw [key]; show z ∈ segment ℝ (f1 P t t) (f1 P t (t + 1))
      rw [f1_lt P t t le_rfl, f1_t1, segment_symm]; exact hz

theorem edgeP2_mem {m : ℕ} {P : SimpleLoop (m + 3)} {t : ℕ} (H : SplitHyp P t) (r : ℕ) (hr : t + r = m + 3) (z : Plane) :
    z ∈ edgeSetP (P2 H r hr).v ↔ (∃ i, t ≤ i ∧ i ≤ m + 2 ∧ z ∈ segment ℝ (VNL P i) (VNL P (i + 1))) ∨ z ∈ segment ℝ (VNL P 0) (VNL P t) := by
  have ht1 := H.ht1
  have ht2 := H.ht2
  have key : ∀ i : Fin (r + 1), segment ℝ ((P2 H r hr).v i) ((P2 H r hr).v (i + 1)) =
      segment ℝ (f2 P t r i.val) (f2 P t r (i.val + 1)) := by
    intro i
    show segment ℝ (f2 P t r i.val) (f2 P t r (i + 1).val) = _
    rw [fin_val_add_one (by omega) i, (f2_per P t r).map_mod_nat]
  have hv : f2 P t r r = VNL P 0 := by rw [f2_lt P t r r le_rfl, show t + r = m + 3 by omega, VNL_m3]
  constructor
  · intro hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    rw [key] at hi
    have hit := i.isLt
    by_cases hlt : i.val < r
    · left; refine ⟨t + i.val, by omega, by omega, ?_⟩
      rw [f2_lt P t r i.val (by omega), f2_lt P t r (i.val + 1) (by omega)] at hi
      simpa [add_assoc] using hi
    · right
      have : i.val = r := by omega
      rw [this, hv, f2_r1] at hi
      exact hi
  · rintro (⟨i, hti, hi2, hz⟩ | hz)
    · refine Set.mem_iUnion.mpr ⟨⟨i - t, by omega⟩, ?_⟩
      rw [key]
      show z ∈ segment ℝ (f2 P t r (i - t)) (f2 P t r (i - t + 1))
      rw [f2_lt P t r (i - t) (by omega), f2_lt P t r (i - t + 1) (by omega)]
      have e1 : t + (i - t) = i := by omega
      have e2 : t + (i - t + 1) = i + 1 := by omega
      rw [e1, e2]; exact hz
    · refine Set.mem_iUnion.mpr ⟨⟨r, by omega⟩, ?_⟩
      rw [key]; show z ∈ segment ℝ (f2 P t r r) (f2 P t r (r + 1))
      rw [hv, f2_r1]; exact hz

end Erdos634.Draft.LaczFormal4E
