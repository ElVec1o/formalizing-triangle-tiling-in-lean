-- Draft/LaczFormalDCG19Ear48.lean -- STEP W2: ADDITIVITY OF THE WINDING NUMBER under the diagonal split: for z not on the diagonal [v,x],
--   windP P z = windP P1 z + windP P2 z  (the two diagonal steps have arguments arg r and arg r⁻¹ = -arg r, r in the slit plane).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4; DCG 48 (2012), Sect. 6), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear47

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4
open Erdos634.Draft.LaczFormal.WN
open Fin.NatCast

namespace Erdos634.Draft.LaczFormal4E

theorem turn_range {k : ℕ} [NeZero k] (hk : 2 ≤ k) (g : ℕ → ℂ) (hper : Function.Periodic g k) (z : ℂ) :
    turnSum (fun i : Fin k => g i.val) z = ∑ i ∈ Finset.range k, Complex.arg ((g (i + 1) - z) / (g i - z)) := by
  unfold turnSum angStep
  rw [← Fin.sum_univ_eq_sum_range (fun i => Complex.arg ((g (i + 1) - z) / (g i - z))) k]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  show Complex.arg ((g (i + 1).val - z) / (g i.val - z)) = _
  rw [fin_val_add_one hk i, hper.map_mod_nat]

theorem arg_cancel (a b z : ℂ) (hz : z ∉ segment ℝ a b) :
    Complex.arg ((b - z) / (a - z)) + Complex.arg ((a - z) / (b - z)) = 0 := by
  have h := ratio_mem_slitPlane hz
  have hne : (b - z) / (a - z) ≠ 0 := Complex.slitPlane_ne_zero h
  have : (a - z) / (b - z) = ((b - z) / (a - z))⁻¹ := by rw [inv_div]
  rw [this, Complex.arg_inv, if_neg (Complex.mem_slitPlane_iff_arg.mp h).1]
  ring

theorem windP_split {m : ℕ} {P : SimpleLoop (m + 3)} {t : ℕ} (H : SplitHyp P t) (r : ℕ) (hr : t + r = m + 3) (z : Plane)
    (hz : z ∉ segment ℝ (VNL P 0) (VNL P t)) :
    windP P.v z = windP (P1 H).v z + windP (P2 H r hr).v z := by
  have ht1 := H.ht1
  have ht2 := H.ht2
  set zc := Erdos634.Draft.LaczFormal.WN.toC z with hzc
  set A : Plane → Plane → ℝ := fun a b => Complex.arg ((Erdos634.Draft.LaczFormal.WN.toC b - zc) / (Erdos634.Draft.LaczFormal.WN.toC a - zc)) with hA
  have eP : turnSum (fun i => Erdos634.Draft.LaczFormal.WN.toC (P.v i)) zc = ∑ i ∈ Finset.range (m + 3), A (VNL P i) (VNL P (i + 1)) := by
    have hper : Function.Periodic (fun j => Erdos634.Draft.LaczFormal.WN.toC (VNL P j)) (m + 3) := fun j => by simp [VNL_per P j]
    have := turn_range (k := m + 3) (by omega) (fun j => Erdos634.Draft.LaczFormal.WN.toC (VNL P j)) hper zc
    rw [← this]
    unfold turnSum angStep
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have h1 : VNL P i.val = P.v i := by unfold VNL; rw [Fin.cast_val_eq_self]
    have h2 : VNL P (i + 1).val = P.v (i + 1) := by unfold VNL; rw [Fin.cast_val_eq_self]
    show _ = Complex.arg ((Erdos634.Draft.LaczFormal.WN.toC (VNL P (i + 1).val) - zc) / (Erdos634.Draft.LaczFormal.WN.toC (VNL P i.val) - zc))
    rw [h1, h2]
  have e1 : turnSum (fun i => Erdos634.Draft.LaczFormal.WN.toC ((P1 H).v i)) zc = ∑ i ∈ Finset.range (t + 1), A (f1 P t i) (f1 P t (i + 1)) := by
    have hper : Function.Periodic (fun j => Erdos634.Draft.LaczFormal.WN.toC (f1 P t j)) (t + 1) := fun j => by simp [f1_per P t j]
    exact turn_range (k := t + 1) (by omega) (fun j => Erdos634.Draft.LaczFormal.WN.toC (f1 P t j)) hper zc
  have e2 : turnSum (fun i => Erdos634.Draft.LaczFormal.WN.toC ((P2 H r hr).v i)) zc = ∑ i ∈ Finset.range (r + 1), A (f2 P t r i) (f2 P t r (i + 1)) := by
    have hper : Function.Periodic (fun j => Erdos634.Draft.LaczFormal.WN.toC (f2 P t r j)) (r + 1) := fun j => by simp [f2_per P t r j]
    exact turn_range (k := r + 1) (by omega) (fun j => Erdos634.Draft.LaczFormal.WN.toC (f2 P t r j)) hper zc
  have hA1 : ∑ i ∈ Finset.range t, A (f1 P t i) (f1 P t (i + 1)) = ∑ i ∈ Finset.range t, A (VNL P i) (VNL P (i + 1)) := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have := Finset.mem_range.mp hi
    rw [f1_lt P t i (by omega), f1_lt P t (i + 1) (by omega)]
  have hB : ∑ i ∈ Finset.range r, A (f2 P t r i) (f2 P t r (i + 1)) = ∑ i ∈ Finset.range r, A (VNL P (t + i)) (VNL P (t + i + 1)) := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have := Finset.mem_range.mp hi
    rw [f2_lt P t r i (by omega), f2_lt P t r (i + 1) (by omega)]
    try rfl
  have hsplit : ∑ i ∈ Finset.range (m + 3), A (VNL P i) (VNL P (i + 1)) =
      ∑ i ∈ Finset.range t, A (VNL P i) (VNL P (i + 1)) + ∑ i ∈ Finset.range r, A (VNL P (t + i)) (VNL P (t + i + 1)) := by
    rw [← hr, Finset.sum_range_add]
  have hv : f2 P t r r = VNL P 0 := by rw [f2_lt P t r r le_rfl, show t + r = m + 3 by omega, VNL_m3]
  have hcan : A (VNL P t) (VNL P 0) + A (VNL P 0) (VNL P t) = 0 := by
    have hz' : zc ∉ segment ℝ (Erdos634.Draft.LaczFormal.WN.toC (VNL P t)) (Erdos634.Draft.LaczFormal.WN.toC (VNL P 0)) := by
      rw [← Erdos634.Draft.LaczFormal.WN.mem_segment_toC, segment_symm]; exact hz
    exact arg_cancel _ _ zc hz'
  unfold windP wind
  rw [eP, e1, e2, hsplit, Finset.sum_range_succ, Finset.sum_range_succ, hA1, hB, f1_lt P t t le_rfl, f1_t1, hv, f2_r1]
  rw [← add_div]
  congr 1
  linarith

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.arg_cancel

#print axioms Erdos634.Draft.LaczFormal4E.windP_split
