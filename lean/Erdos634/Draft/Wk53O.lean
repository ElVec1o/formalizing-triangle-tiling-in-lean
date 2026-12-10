import Erdos634.Draft.Wk53N

/-!
# Wk53O: the interior angles of the extended loop `A'` at all its vertices (DCG 19 Lemma 8: `alpha - delta`, unchanged, `pi - delta`, `delta + pi`, `delta + pi`)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 8.
For `g = fun j => extV P X Z Y j.val` (`X, Z, Y` = `pX, pZ, pY` of the frame at `v_0`):
* `angA_zero`: `intAngle g 0 = alpha - delta` (`alpha = intAngle v 0`); `angA_old`: `intAngle g k = intAngle P.v k` for `1 <= k <= n - 1`;
* `angA_X`: `intAngle g n = pi - delta`; `angA_Z`: `intAngle g (n+1) = delta + pi`; `angA_Y`: `intAngle g (n+2) = delta + pi`.
-/

namespace Erdos634.Draft.Wk53

open scoped Classical RealInnerProductSpace Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk50 Erdos634.Draft.Wk51
open Erdos634.Draft.Wk52 (nx fin_val_succ inj_simple)
open Erdos634.Draft.Wk25Shoe (shoe cc)

theorem intAngle_P_nat {n : ℕ} [NeZero n] (P : SimpleLoop n) {k : ℕ} (hk : k < n) :
    intAngle P.v ⟨k, hk⟩ = intAngle3 (vNP P (if k = 0 then n - 1 else k - 1)) (vNP P k) (vNP P (nx n k)) := by
  have h := intAngle_nat P.three_le (vNP P) ⟨k, hk⟩
  rw [← vNP_eq_val P] at h
  exact h

section
variable {n : ℕ} [NeZero n] (P : SimpleLoop n) (hn3 : 3 ≤ n) {u : Plane} (hu : ‖u‖ = 1) {D lam α δ a c : ℝ}
  (hpred : vNP P (n - 1) = fpt (vNP P 0) u D 0)
  (hq : vNP P 1 = fpt (vNP P 0) u (lam * Real.cos α) (lam * Real.sin α)) (hlam : 0 < lam)
  (hδ0 : 0 < δ) (hδ1 : δ < Real.pi) (hα0 : δ < α) (hα1 : α < 2 * Real.pi) (hT : TDat a c δ) (haD : a < D)
  (g : Fin (n + 3) → Plane)
  (hg : ∀ j : Fin (n + 3), g j = extV P (pX (vNP P 0) u a) (pZ (vNP P 0) u a c δ) (pY (vNP P 0) u c δ) j.val)
include hn3 hg

theorem angA_key (k : ℕ) (hk : k < n + 3) :
    intAngle g ⟨k, hk⟩ = intAngle3
      (extV P (pX (vNP P 0) u a) (pZ (vNP P 0) u a c δ) (pY (vNP P 0) u c δ) (if k = 0 then n + 2 else k - 1))
      (extV P (pX (vNP P 0) u a) (pZ (vNP P 0) u a c δ) (pY (vNP P 0) u c δ) k)
      (extV P (pX (vNP P 0) u a) (pZ (vNP P 0) u a c δ) (pY (vNP P 0) u c δ) (nx (n + 3) k)) := by
  have hgf : g = fun i : Fin (n + 3) => extV P (pX (vNP P 0) u a) (pZ (vNP P 0) u a c δ) (pY (vNP P 0) u c δ) i.val := funext hg
  rw [hgf]
  exact intAngle_nat (by omega) _ ⟨k, hk⟩

include hu hpred hq hlam hδ0 hδ1 hα0 hα1 hT haD

theorem angA_zero : intAngle g ⟨0, by omega⟩ = α - δ := by
  rw [angA_key P hn3 g hg 0 (by omega), if_pos rfl, show nx (n + 3) 0 = 1 by unfold nx; rw [if_pos (by omega)],
    show n + 2 = n + 2 from rfl, ext_n2, ext_lt _ _ _ _ (by omega : 0 < n), ext_lt _ _ _ _ (by omega : 1 < n), hq]
  unfold pY
  exact ang_zero hu (vNP P 0) hT hlam hδ0 hα0 hα1

theorem angA_old {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < n) :
    intAngle g ⟨k, by omega⟩ = intAngle P.v ⟨k, hk2⟩ := by
  rw [angA_key P hn3 g hg k (by omega), intAngle_P_nat P hk2, if_neg (by omega), if_neg (by omega)]
  rcases (by omega : k + 2 ≤ n ∨ k + 1 = n) with h | h
  · rw [nx_lt3 (n := n) (k := k) (by omega), show nx n k = k + 1 by unfold nx; rw [if_pos (by omega)],
      ext_lt _ _ _ _ (by omega : k - 1 < n), ext_lt _ _ _ _ (by omega : k < n), ext_lt _ _ _ _ (by omega : k + 1 < n)]
  · rw [nx_lt3 (n := n) (k := k) (by omega), show k + 1 = n by omega, ext_n, ext_lt _ _ _ _ (by omega : k - 1 < n),
      ext_lt _ _ _ _ (by omega : k < n), show nx n k = 0 by unfold nx; rw [if_neg (by omega)]]
    have e1 : n - 1 = k := by omega
    have h1 : vNP P k = fpt (vNP P 0) u D 0 := by rw [← hpred, e1]
    rw [h1]
    unfold pX
    have := ang_pred hu (vNP P 0) hT haD (vNP P (k - 1))
    rw [fpt_zero] at this
    exact this

theorem angA_X : intAngle g ⟨n, by omega⟩ = Real.pi - δ := by
  rw [angA_key P hn3 g hg n (by omega), if_neg (by omega), show n - 1 = n - 1 from rfl, nx_lt3 (n := n) (k := n) (by omega),
    ext_lt _ _ _ _ (by omega : n - 1 < n), ext_n, ext_n1, hpred]
  unfold pX pZ
  exact ang_X hu (vNP P 0) hT haD hδ0 hδ1

theorem angA_Z : intAngle g ⟨n + 1, by omega⟩ = δ + Real.pi := by
  rw [angA_key P hn3 g hg (n + 1) (by omega), if_neg (by omega), show n + 1 - 1 = n by omega,
    nx_lt3 (n := n) (k := n + 1) (by omega), ext_n, ext_n1, ext_n2]
  unfold pX pZ pY
  exact ang_Z hu (vNP P 0) hT hδ0 hδ1

theorem angA_Y : intAngle g ⟨n + 2, by omega⟩ = δ + Real.pi := by
  rw [angA_key P hn3 g hg (n + 2) (by omega), if_neg (by omega), show n + 2 - 1 = n + 1 by omega,
    show nx (n + 3) (n + 2) = 0 from nx_last3, ext_n1, ext_n2, ext_lt _ _ _ _ (by omega : 0 < n)]
  unfold pZ pY
  have := ang_Y hu (vNP P 0) hT hδ0 hδ1
  rw [fpt_zero] at this
  exact this

end

end Erdos634.Draft.Wk53
