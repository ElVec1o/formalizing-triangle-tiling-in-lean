import Erdos634.Draft.Wk53K

/-!
# Wk53L: the interior angles of the new corners (DCG 19 Lemma 8) and the generic step-sum splitting

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 8.
Frame `(u, vv u)` at `V`; `Pr = (D,0)`, `X = (a,0)`, `Z = (a - c cos d, c sin d)`, `Y = (c cos d, c sin d)`, `V = (0,0)`.  With `corner_frame_u` (Wk53B):
* `ang_zero`: the corner `Y V q` with `q = V + lam (cos al u + sin al vv u)` has interior angle `al - d` (the angle of `A'` at `V`: `(p-1) delta + r gamma`).
* `ang_X`: `Pr X Z` has interior angle `pi - d` (`= gamma` for `gamma + d = pi`); `ang_Z`: `X Z Y` and `ang_Y`: `Z Y V` have interior angle `d + pi`.
* `ang_pred`: the corner `pp Pr X` has the interior angle of `pp Pr V` (`X` on the ray from `Pr` to `V`).
* `sum_A`, `sum_ext`: for any step function `phi`, the cyclic sum over `P` and over the extended loop `g` differ by the new steps (`wind_ext` and `shoe_ext` are instances).
* `shoe_ext`: `shoe g - shoe P = cc Pr X + cc X Z + cc Z Y + cc Y V - cc Pr V`, and `shoe_frame`: that combination is `-(2a - 2 c cos d) c sin d` in the frame.
-/

namespace Erdos634.Draft.Wk53

open scoped Classical RealInnerProductSpace Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk50 Erdos634.Draft.Wk51
open Erdos634.Draft.Wk52 (nx fin_val_succ)
open Erdos634.Draft.Wk25Shoe (shoe cc)

section
variable {u : Plane} (hu : ‖u‖ = 1) (V : Plane) {a c δ D : ℝ} (hT : TDat a c δ)
include hu hT

theorem ang_zero {α lam : ℝ} (hlam : 0 < lam) (hδ0 : 0 < δ) (hα0 : δ < α) (hα1 : α < 2 * Real.pi) :
    intAngle3 (fpt V u (c * Real.cos δ) (c * Real.sin δ)) V (fpt V u (lam * Real.cos α) (lam * Real.sin α)) = α - δ := by
  have e1 : fpt V u (c * Real.cos δ) (c * Real.sin δ) = V + c • (Real.cos δ • u + Real.sin δ • vv u) := by unfold fpt; module
  have e2 : fpt V u (lam * Real.cos α) (lam * Real.sin α) = V + lam • (Real.cos α • u + Real.sin α • vv u) := by unfold fpt; module
  rw [e1, e2]
  refine corner_frame_u hu V hT.hc hlam (Real.cos_sq_add_sin_sq δ) (Real.cos_sq_add_sin_sq α) (by linarith) (by linarith [Real.pi_pos]) ?_ ?_
  · rw [Real.cos_sub]; ring
  · rw [Real.sin_sub]; ring

theorem ang_X (haD : a < D) (hδ0 : 0 < δ) (hδ1 : δ < Real.pi) :
    intAngle3 (fpt V u D 0) (fpt V u a 0) (fpt V u (a - c * Real.cos δ) (c * Real.sin δ)) = Real.pi - δ := by
  have e1 : fpt V u D 0 = fpt V u a 0 + (D - a) • ((1 : ℝ) • u + (0 : ℝ) • vv u) := by unfold fpt; module
  have e2 : fpt V u (a - c * Real.cos δ) (c * Real.sin δ) = fpt V u a 0 + c • ((-Real.cos δ) • u + Real.sin δ • vv u) := by unfold fpt; module
  rw [e1, e2]
  refine corner_frame_u hu (fpt V u a 0) (sub_pos.mpr haD) hT.hc (by norm_num) (by nlinarith [Real.cos_sq_add_sin_sq δ]) (by linarith)
    (by linarith [Real.pi_pos]) ?_ ?_
  · rw [Real.cos_pi_sub]; ring
  · rw [Real.sin_pi_sub]; ring

theorem ang_Z (hδ0 : 0 < δ) (hδ1 : δ < Real.pi) :
    intAngle3 (fpt V u a 0) (fpt V u (a - c * Real.cos δ) (c * Real.sin δ)) (fpt V u (c * Real.cos δ) (c * Real.sin δ)) = δ + Real.pi := by
  have e1 : fpt V u a 0 = fpt V u (a - c * Real.cos δ) (c * Real.sin δ) + c • (Real.cos δ • u + (-Real.sin δ) • vv u) := by unfold fpt; module
  have e2 : fpt V u (c * Real.cos δ) (c * Real.sin δ) =
      fpt V u (a - c * Real.cos δ) (c * Real.sin δ) + (a - 2 * c * Real.cos δ) • ((-1 : ℝ) • u + (0 : ℝ) • vv u) := by unfold fpt; module
  rw [e1, e2]
  refine corner_frame_u hu _ hT.hc hT.ht (by nlinarith [Real.cos_sq_add_sin_sq δ]) (by norm_num) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]) ?_ ?_
  · rw [Real.cos_add_pi]; ring
  · rw [Real.sin_add_pi]; ring

theorem ang_Y (hδ0 : 0 < δ) (hδ1 : δ < Real.pi) :
    intAngle3 (fpt V u (a - c * Real.cos δ) (c * Real.sin δ)) (fpt V u (c * Real.cos δ) (c * Real.sin δ)) (fpt V u 0 0) = δ + Real.pi := by
  have e1 : fpt V u (a - c * Real.cos δ) (c * Real.sin δ) =
      fpt V u (c * Real.cos δ) (c * Real.sin δ) + (a - 2 * c * Real.cos δ) • ((1 : ℝ) • u + (0 : ℝ) • vv u) := by unfold fpt; module
  have e2 : fpt V u 0 0 = fpt V u (c * Real.cos δ) (c * Real.sin δ) + c • ((-Real.cos δ) • u + (-Real.sin δ) • vv u) := by unfold fpt; module
  rw [e1, e2]
  refine corner_frame_u hu _ hT.ht hT.hc (by norm_num) (by nlinarith [Real.cos_sq_add_sin_sq δ]) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]) ?_ ?_
  · rw [Real.cos_add_pi]; ring
  · rw [Real.sin_add_pi]; ring

theorem ang_pred (haD : a < D) (pp : Plane) :
    intAngle3 pp (fpt V u D 0) (fpt V u a 0) = intAngle3 pp (fpt V u D 0) (fpt V u 0 0) := by
  have hD : 0 < D := lt_trans hT.ha haD
  refine intAngle3_ray pp (fpt V u D 0) (fpt V u 0 0) pp (fpt V u a 0) (s := 1) (t := (D - a) / D) one_pos
    (div_pos (sub_pos.mpr haD) hD) (by simp) ?_
  have e : fpt V u a 0 - fpt V u D 0 = (a - D) • u := by unfold fpt; module
  have e' : fpt V u 0 0 - fpt V u D 0 = (0 - D) • u := by unfold fpt; module
  rw [e, e', smul_smul]
  congr 1
  field_simp
  ring

end

/-! ### generic step sums -/

section
variable {n : ℕ} [NeZero n]

theorem sum_A (hn3 : 3 ≤ n) (φ : Plane → Plane → ℝ) (P : SimpleLoop n) :
    ∑ i : Fin n, φ (P.v i) (P.v (i + 1)) = ∑ k ∈ Finset.range (n - 1), φ (vNP P k) (vNP P (k + 1)) + φ (vNP P (n - 1)) (vNP P 0) := by
  have hnn : n - 1 + 1 = n := by omega
  have e : ∑ i : Fin n, φ (P.v i) (P.v (i + 1)) = ∑ k ∈ Finset.range n, φ (vNP P k) (vNP P (k + 1)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => φ (vNP P k) (vNP P (k + 1))) n]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have h1 : vNP P i.val = P.v i := by unfold vNP; rw [Fin.cast_val_eq_self]
    have h2 : vNP P (i.val + 1) = P.v (i + 1) := by rw [vNP_succ, Fin.cast_val_eq_self]
    rw [h1, h2]
  have hr : Finset.range n = Finset.range (n - 1 + 1) := by rw [hnn]
  rw [e, hr, Finset.sum_range_succ, hnn, vNP_n0]

theorem sum_ext (hn3 : 3 ≤ n) (φ : Plane → Plane → ℝ) (P : SimpleLoop n) (X Z Y : Plane) (g : Fin (n + 3) → Plane)
    (hg : ∀ j : Fin (n + 3), g j = extV P X Z Y j.val) :
    ∑ i : Fin (n + 3), φ (g i) (g (i + 1)) =
      ∑ k ∈ Finset.range (n - 1), φ (vNP P k) (vNP P (k + 1)) + φ (vNP P (n - 1)) X + φ X Z + φ Z Y + φ Y (vNP P 0) := by
  have hnn : n - 1 + 1 = n := by omega
  have e : ∑ i : Fin (n + 3), φ (g i) (g (i + 1)) =
      ∑ k ∈ Finset.range (n + 3), φ (extV P X Z Y k) (extV P X Z Y (nx (n + 3) k)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => φ (extV P X Z Y k) (extV P X Z Y (nx (n + 3) k))) (n + 3)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hg i, hg (i + 1), fin_val_succ (by omega) i]
  have hr : Finset.range (n + 3) = Finset.range (n - 1 + 1 + 1 + 1 + 1) := by congr 1; omega
  rw [e, hr, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  have t1 : ∑ k ∈ Finset.range (n - 1), φ (extV P X Z Y k) (extV P X Z Y (nx (n + 3) k)) =
      ∑ k ∈ Finset.range (n - 1), φ (vNP P k) (vNP P (k + 1)) := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk' := Finset.mem_range.mp hk
    rw [nx_lt3 (n := n) (k := k) (by omega), ext_lt P X Z Y (by omega), ext_lt P X Z Y (by omega)]
  have t2 : φ (extV P X Z Y (n - 1)) (extV P X Z Y (nx (n + 3) (n - 1))) = φ (vNP P (n - 1)) X := by
    rw [nx_lt3 (n := n) (k := n - 1) (by omega), hnn, ext_lt P X Z Y (by omega), ext_n]
  have t3 : φ (extV P X Z Y (n - 1 + 1)) (extV P X Z Y (nx (n + 3) (n - 1 + 1))) = φ X Z := by
    rw [hnn, nx_lt3 (n := n) (k := n) (by omega), ext_n, ext_n1]
  have t4 : φ (extV P X Z Y (n - 1 + 1 + 1)) (extV P X Z Y (nx (n + 3) (n - 1 + 1 + 1))) = φ Z Y := by
    rw [hnn, nx_lt3 (n := n) (k := n + 1) (by omega), ext_n1, ext_n2]
  have t5 : φ (extV P X Z Y (n - 1 + 1 + 1 + 1)) (extV P X Z Y (nx (n + 3) (n - 1 + 1 + 1 + 1))) = φ Y (vNP P 0) := by
    rw [show n - 1 + 1 + 1 + 1 = n + 2 by omega, nx_last3, ext_n2, ext_lt P X Z Y (by omega)]
  rw [t1, t2, t3, t4, t5]

theorem shoe_ext (hn3 : 3 ≤ n) (P : SimpleLoop n) (X Z Y : Plane) (g : Fin (n + 3) → Plane)
    (hg : ∀ j : Fin (n + 3), g j = extV P X Z Y j.val) :
    shoe g = shoe P.v + (cc (vNP P (n - 1)) X + cc X Z + cc Z Y + cc Y (vNP P 0) - cc (vNP P (n - 1)) (vNP P 0)) := by
  unfold shoe
  rw [sum_ext hn3 cc P X Z Y g hg, sum_A hn3 cc P]
  ring

end

theorem shoe_frame {u : Plane} (hu : ‖u‖ = 1) (V : Plane) (a c δ D : ℝ) :
    cc (fpt V u D 0) (fpt V u a 0) + cc (fpt V u a 0) (fpt V u (a - c * Real.cos δ) (c * Real.sin δ)) +
      cc (fpt V u (a - c * Real.cos δ) (c * Real.sin δ)) (fpt V u (c * Real.cos δ) (c * Real.sin δ)) +
      cc (fpt V u (c * Real.cos δ) (c * Real.sin δ)) (fpt V u 0 0) - cc (fpt V u D 0) (fpt V u 0 0) =
    -(2 * a - 2 * (c * Real.cos δ)) * (c * Real.sin δ) := by
  have h := Erdos634.Draft.Wk48.norm_sq_eq u
  rw [hu] at h
  have h' : u 0 ^ 2 + u 1 ^ 2 = 1 := by linarith
  unfold cc fpt
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vv_0, vv_1]
  linear_combination (-(2 * a - 2 * (c * Real.cos δ)) * (c * Real.sin δ)) * h'

end Erdos634.Draft.Wk53
