import Erdos634.Draft.Wk53H

/-!
# Wk53I: the simplicity of `A'` (DCG 19 Lemma 8: the loop `v_0, ..., v_{n-1}, X, Z, Y` after deleting the trapezoid at `v_0`)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 8.
`simple_after_del`: for a `SimpleLoop P` (`n >= 3`) with frame `(u, vv u)` at `V = v_0` (`v_{n-1} = V + D u`, `v_1 = V + lam (cos alpha u + sin alpha vv u)`), `0 < delta < pi`, `delta < alpha < 2 pi`,
the trapezoid data `TDat a c delta`, `a < D`, and a clearance `rho > a + 2c` of all old edges `[v_k, v_{k+1}]`, `1 <= k <= n-2`, from `V`, the extended loop
`v_0, ..., v_{n-1}, X, Z, Y` is a `SimpleLoop (n+3)`.  (The clearance `rho` exists: the edges `1..n-2` are a compact set missing `V`, see `exists_clearance`.)
-/

namespace Erdos634.Draft.Wk53

open scoped Classical RealInnerProductSpace
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk50 Erdos634.Draft.Wk51

/-- the extended vertices in frame coordinates -/
noncomputable def pX (V : Plane) (u : Plane) (a : ℝ) : Plane := fpt V u a 0
noncomputable def pZ (V : Plane) (u : Plane) (a c δ : ℝ) : Plane := fpt V u (a - c * Real.cos δ) (c * Real.sin δ)
noncomputable def pY (V : Plane) (u : Plane) (c δ : ℝ) : Plane := fpt V u (c * Real.cos δ) (c * Real.sin δ)

theorem simple_after_del {n : ℕ} [NeZero n] (P : SimpleLoop n) (hn3 : 3 ≤ n) {u : Plane} (hu : ‖u‖ = 1) {D lam α δ a c : ℝ}
    (hpred : vNP P (n - 1) = fpt (vNP P 0) u D 0) (hlam : 0 < lam)
    (hq : vNP P 1 = fpt (vNP P 0) u (lam * Real.cos α) (lam * Real.sin α))
    (hδ0 : 0 < δ) (hδ1 : δ < Real.pi) (hα0 : δ < α) (hα1 : α < 2 * Real.pi) (hT : TDat a c δ) (haD : a < D) {ρ : ℝ}
    (hρ : ∀ k, 1 ≤ k → k + 2 ≤ n → ∀ z ∈ segment ℝ (vNP P k) (vNP P (k + 1)), ρ ≤ ‖z - vNP P 0‖) (hρa : a + 2 * c < ρ) :
    ∃ P' : SimpleLoop (n + 3), P'.v = fun j : Fin (n + 3) => extV P (pX (vNP P 0) u a) (pZ (vNP P 0) u a c δ) (pY (vNP P 0) u c δ) j.val := by
  set V := vNP P 0 with hV
  have hV0 : vNP P n = fpt V u 0 0 := by rw [vNP_n0, fpt_zero]
  have hq' : vNP P (n + 1) = vNP P 1 := vNP_n1 P
  have h0 : vNP P 0 = fpt V u 0 0 := by rw [fpt_zero]
  unfold pX pZ pY
  refine simpleLoop_ext P _ _ _ hn3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hpred, hV0]; exact hXs_geo hu V hT haD
  · rw [hpred, hV0]; exact hXv_geo hu V hT haD
  · rw [hpred]; exact hab_geo hu V hT haD
  · exact hbc_geo hu V hT haD
  · rw [hV0]; exact hcd_geo hu V hT haD
  · rw [hV0, hq', hq]; exact hd0_geo hu V hδ0 hδ1 hα0 hα1 hlam hT
  · rw [hpred]; exact hac_geo hu V hT haD
  · rw [hpred, hV0]; exact had_geo hu V hT haD
  · rw [hV0]; exact hbd_geo hu V hT haD
  · rw [h0, hq]; exact hb0_geo hu V hδ0 hδ1 hα0 hα1 hlam hT
  · rw [h0, hq]; exact hc0_geo hu V hδ0 hδ1 hα0 hα1 hlam hT
  · intro k h1 h2
    exact disj_of_far (hρ k h1 h2) hρa (fun z hz => edge_b_norm hu V hT hz)
  · intro k h1 h2
    exact disj_of_far (hρ k h1 h2) hρa (fun z hz => edge_c_norm hu V hT hz)
  · intro k h1 h2
    rw [hV0]
    exact disj_of_far (hρ k h1 h2) hρa (fun z hz => edge_d_norm hu V hT hz)

end Erdos634.Draft.Wk53
