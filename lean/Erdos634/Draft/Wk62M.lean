import Erdos634.Draft.Wk62L
import Erdos634.Draft.Wk53O

/-!
# Wk62M: DCG 19 Theorem 3, Case I: the interior angles of `A'` at all its vertices (atom T3-3e)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3, Case I.
For the extended loop `g = fun j => extVL P (chainW h hu O) j.val` (`P'` of `trapDec_fan_surgery`), `n + k + 2` vertices, with `gamma = pi / k` the fan angle (`delta = pi - gamma`):
* `ang_old`: `intAngle g i = intAngle P.v i` for every old vertex `i < n` (the neighbours at `v_0`, `v_{n-1}` move along the same ray);
* `ang_Qn`: `intAngle g n = gamma` (at `Q`, `= pi - delta`); `ang_mid`: `intAngle g (n + j) = pi + gamma` for `1 <= j <= k` (at `o_k, ..., o_1`, `= 2 pi - delta`); `ang_P2`: `intAngle g (n + k + 1) = pi - gamma` (at `P_2`, `= delta`).
-/

namespace Erdos634.Draft.Wk62

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk50 Erdos634.Draft.Wk51 Erdos634.Draft.Wk53
open Erdos634.Draft.Wk52 (nx)
open Erdos634.Draft.Wk61 (extVL extL_lt extL_chain nxL_lt nxL_last)
open Erdos634.Draft.Wk61 Real FanDat

theorem fpt_sub (O u : Plane) (x y : ℝ) : fpt O u x 0 - fpt O u y 0 = (x - y) • u := by unfold fpt; module

section
variable {n : ℕ} [NeZero n] {k : ℕ} {γ l c : ℝ} (P : SimpleLoop n) (hn3 : 3 ≤ n) (h : FanDat k γ l c) {u : Plane} (hu : ‖u‖ = 1)
  (O : Plane) {d : ℝ} (hd : 0 < d) (hv0 : vNP P n = fpt O u (-d) 0) (hvn : vNP P (n - 1) = fpt O u d 0)
  (hb : bb c l γ < d) (hrb : rho c l γ ^ k * bb c l γ < d)
  (g : Fin (n + k + 2) → Plane) (hg : ∀ j : Fin (n + k + 2), g j = extVL P (chainW h hu O) j.val)

include hn3 hg in
theorem angL_key (k' : ℕ) (hk' : k' < n + k + 2) :
    intAngle g ⟨k', hk'⟩ = intAngle3 (extVL P (chainW h hu O) (if k' = 0 then n + k + 2 - 1 else k' - 1))
      (extVL P (chainW h hu O) k') (extVL P (chainW h hu O) (nx (n + k + 2) k')) := by
  have hgf : g = fun i : Fin (n + k + 2) => extVL P (chainW h hu O) i.val := funext hg
  rw [hgf]
  exact intAngle_nat (by omega) _ ⟨k', hk'⟩

theorem chainW_zero_eq : chainW h hu O 0 = fpt O u (rho c l γ ^ k * bb c l γ) 0 := by
  rw [chain_pt h hu O (by omega), Nat.sub_zero, vx_last, vy_last, neg_neg]

theorem chainW_last_eq : chainW h hu O (k + 1) = fpt O u (-bb c l γ) 0 := by
  rw [chain_pt h hu O le_rfl, Nat.sub_self, vx_zero, vy_zero]

include hn3 hv0 hvn hrb hg in
theorem ang_Qn : intAngle g ⟨n, by omega⟩ = γ := by
  rw [angL_key P hn3 h hu O g hg n (by omega), if_neg (by omega), nxL_lt (N := n + k + 2) (k := n) (by omega),
    extL_lt P (chainW h hu O) (by omega : n - 1 < n), hvn]
  have c0 : extVL P (chainW h hu O) n = chainW h hu O 0 := extL_chain P (chainW h hu O) 0
  have c1 : extVL P (chainW h hu O) (n + 1) = chainW h hu O 1 := extL_chain P (chainW h hu O) 1
  rw [c0, c1]
  exact corner_Q h hu O hrb

include hn3 hg in
theorem ang_mid {j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) : intAngle g ⟨n + j, by omega⟩ = Real.pi + γ := by
  rw [angL_key P hn3 h hu O g hg (n + j) (by omega), if_neg (by omega), nxL_lt (N := n + k + 2) (k := n + j) (by omega)]
  have e1 : n + j - 1 = n + (j - 1) := by omega
  rw [e1, extL_chain P (chainW h hu O) (j - 1), extL_chain P (chainW h hu O) j,
    show n + j + 1 = n + (j + 1) by ring, extL_chain P (chainW h hu O) (j + 1)]
  have := corner_mid h hu O (m := k - j) (by omega)
  have a1 : k + 1 - (j - 1) = k - j + 2 := by omega
  have a2 : k + 1 - j = k - j + 1 := by omega
  have a3 : k + 1 - (j + 1) = k - j := by omega
  unfold chainW
  rw [a1, a2, a3]
  exact this

include hn3 hv0 hb hg in
theorem ang_P2 : intAngle g ⟨n + k + 1, by omega⟩ = Real.pi - γ := by
  rw [angL_key P hn3 h hu O g hg (n + k + 1) (by omega), if_neg (by omega)]
  have hl : nx (n + k + 2) (n + k + 1) = 0 := by unfold nx; rw [if_neg (by omega)]
  rw [hl, show n + k + 1 - 1 = n + k by omega, extL_chain P (chainW h hu O) k,
    show n + k + 1 = n + (k + 1) by ring, extL_chain P (chainW h hu O) (k + 1), extL_lt P (chainW h hu O) (by omega : 0 < n),
    ← vNP_n0, hv0]
  have := corner_P2 h hu O hb
  have a1 : k + 1 - k = 1 := by omega
  have a2 : k + 1 - (k + 1) = 0 := by omega
  unfold chainW
  rw [a1, a2]
  exact this

include hn3 hv0 hvn hb hrb hd hg in
theorem ang_old {i : ℕ} (hi : i < n) : intAngle g ⟨i, by omega⟩ = intAngle P.v ⟨i, hi⟩ := by
  have hpos := h.bb_pos
  have hq := rhob_pos h
  rw [angL_key P hn3 h hu O g hg i (by omega), Erdos634.Draft.Wk53.intAngle_P_nat P hi]
  rcases (by omega : i = 0 ∨ i = n - 1 ∨ (1 ≤ i ∧ i + 2 ≤ n)) with h0 | h1 | ⟨h2, h3⟩
  · subst h0
    rw [if_pos rfl, if_pos rfl, show nx (n + k + 2) 0 = 1 by unfold nx; rw [if_pos (by omega)],
      show nx n 0 = 1 by unfold nx; rw [if_pos (by omega)], extL_lt P (chainW h hu O) (by omega : 0 < n),
      extL_lt P (chainW h hu O) (by omega : 1 < n), show n + k + 2 - 1 = n + (k + 1) by omega,
      extL_chain P (chainW h hu O) (k + 1), chainW_last_eq h hu O, hvn, ← vNP_n0 P, hv0]
    refine intAngle3_ray (fpt O u d 0) (fpt O u (-d) 0) (vNP P 1) (fpt O u (-bb c l γ) 0) (vNP P 1)
      (s := (d - bb c l γ) / (2 * d)) (t := 1) (div_pos (by linarith) (by positivity)) one_pos ?_ (by rw [one_smul])
    rw [fpt_sub, fpt_sub, smul_smul]
    congr 1
    field_simp
    ring
  · subst h1
    have hn1 : n - 1 ≠ 0 := by omega
    have c0 : extVL P (chainW h hu O) n = chainW h hu O 0 := extL_chain P (chainW h hu O) 0
    rw [if_neg hn1, if_neg hn1, show nx (n + k + 2) (n - 1) = n by unfold nx; rw [if_pos (by omega)]; omega,
      show nx n (n - 1) = 0 by unfold nx; rw [if_neg (by omega)], extL_lt P (chainW h hu O) (by omega : n - 1 - 1 < n),
      extL_lt P (chainW h hu O) (by omega : n - 1 < n), c0, chainW_zero_eq h hu O, hvn, ← vNP_n0 P, hv0]
    refine intAngle3_ray (vNP P (n - 1 - 1)) (fpt O u d 0) (fpt O u (-d) 0) (vNP P (n - 1 - 1))
      (fpt O u (rho c l γ ^ k * bb c l γ) 0) (s := 1) (t := (d - rho c l γ ^ k * bb c l γ) / (2 * d)) one_pos
      (div_pos (by linarith) (by positivity)) (by rw [one_smul]) ?_
    rw [fpt_sub, fpt_sub, smul_smul]
    congr 1
    field_simp
    ring
  · rw [if_neg (by omega), if_neg (by omega), show nx (n + k + 2) i = i + 1 by unfold nx; rw [if_pos (by omega)],
      show nx n i = i + 1 by unfold nx; rw [if_pos (by omega)], extL_lt P (chainW h hu O) (by omega : i - 1 < n),
      extL_lt P (chainW h hu O) (by omega : i < n), extL_lt P (chainW h hu O) (by omega : i + 1 < n)]

end

end Erdos634.Draft.Wk62
