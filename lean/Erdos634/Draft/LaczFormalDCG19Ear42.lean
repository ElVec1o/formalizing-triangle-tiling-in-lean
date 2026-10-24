-- Draft/LaczFormalDCG19Ear42.lean -- STEP D3f: PARITY OF THE SPLIT.  parF P = parF P1 + parF P2 pointwise (the two copies of the diagonal cancel in ZMod 2).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear41

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4
open Fin.NatCast

namespace Erdos634.Draft.LaczFormal4E

theorem parF_range {k : ℕ} [NeZero k] (hk : 2 ≤ k) (g : ℕ → Plane) (hper : Function.Periodic g k) (x : Plane) :
    ∑ i : Fin k, crossc (g i.val) (g (i + 1).val) x = ∑ i ∈ Finset.range k, crossc (g i) (g (i + 1)) x := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => crossc (g i) (g (i + 1)) x) k]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [fin_val_add_one hk i, hper.map_mod_nat]

theorem VNL_per {m : ℕ} (P : SimpleLoop (m + 3)) : Function.Periodic (VNL P) (m + 3) := by
  intro j; unfold VNL; simp

theorem parF_P_range {m : ℕ} (P : SimpleLoop (m + 3)) (x : Plane) :
    parF P.v x = ∑ i ∈ Finset.range (m + 3), crossc (VNL P i) (VNL P (i + 1)) x := by
  unfold parF
  rw [← parF_range (by omega) (VNL P) (VNL_per P) x]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h1 : VNL P i.val = P.v i := by unfold VNL; rw [Fin.cast_val_eq_self]
  have h2 : VNL P (i + 1).val = P.v (i + 1) := by unfold VNL; rw [Fin.cast_val_eq_self]
  rw [h1, h2]

theorem parF_split {m : ℕ} {P : SimpleLoop (m + 3)} {t : ℕ} (H : SplitHyp P t) (r : ℕ) (hr : t + r = m + 3) (x : Plane) :
    parF (P1 H).v x + parF (P2 H r hr).v x = parF P.v x := by
  have ht1 := H.ht1
  have ht2 := H.ht2
  have e1 : parF (P1 H).v x = ∑ i ∈ Finset.range (t + 1), crossc (f1 P t i) (f1 P t (i + 1)) x := by
    unfold parF
    exact parF_range (by omega) (f1 P t) (f1_per P t) x
  have e2 : parF (P2 H r hr).v x = ∑ i ∈ Finset.range (r + 1), crossc (f2 P t r i) (f2 P t r (i + 1)) x := by
    unfold parF
    exact parF_range (by omega) (f2 P t r) (f2_per P t r) x
  rw [e1, e2, parF_P_range, Finset.sum_range_succ, Finset.sum_range_succ]
  have hA : ∑ i ∈ Finset.range t, crossc (f1 P t i) (f1 P t (i + 1)) x = ∑ i ∈ Finset.range t, crossc (VNL P i) (VNL P (i + 1)) x := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have := Finset.mem_range.mp hi
    rw [f1_lt P t i (by omega), f1_lt P t (i + 1) (by omega)]
  have hB : ∑ i ∈ Finset.range r, crossc (f2 P t r i) (f2 P t r (i + 1)) x = ∑ i ∈ Finset.range r, crossc (VNL P (t + i)) (VNL P (t + i + 1)) x := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have := Finset.mem_range.mp hi
    rw [f2_lt P t r i (by omega), f2_lt P t r (i + 1) (by omega)]
    try rfl
  have hsplit : ∑ i ∈ Finset.range (m + 3), crossc (VNL P i) (VNL P (i + 1)) x =
      ∑ i ∈ Finset.range t, crossc (VNL P i) (VNL P (i + 1)) x + ∑ i ∈ Finset.range r, crossc (VNL P (t + i)) (VNL P (t + i + 1)) x := by
    rw [← hr, Finset.sum_range_add]
  have hv : f2 P t r r = VNL P 0 := by rw [f2_lt P t r r le_rfl, show t + r = m + 3 by omega, VNL_m3]
  rw [hA, hB, hsplit, f1_lt P t t le_rfl, f1_t1, hv, f2_r1, crossc_symm (VNL P 0) (VNL P t) x]
  generalize ∑ i ∈ Finset.range t, crossc (VNL P i) (VNL P (i + 1)) x = a
  generalize ∑ i ∈ Finset.range r, crossc (VNL P (t + i)) (VNL P (t + i + 1)) x = b
  generalize crossc (VNL P t) (VNL P 0) x = c
  revert a b c; decide

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.parF_split
