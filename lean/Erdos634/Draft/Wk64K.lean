import Erdos634.Draft.Wk64J
import Erdos634.Draft.Wk62M

/-!
# Wk64K: DCG 19 Theorem 3, Case II: the interior angles of `A'` at all its vertices (atom T3-2c-e, part 2)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3, Case II.
For the extended loop `g = fun j => extVL P W j.val` (`P'` of `trapDec_D_surgery`, `n + (2h+1) + 2` vertices, `W = gW Q`) with `K gamma = 2 pi`:
* `angL_key_gen`, `ang_old_gen`: the angle at an old vertex is unchanged (generic chain with `W 0 = fpt O u xa 0`, `W (M+1) = fpt O u xb 0`, `-d < xb < xa < d`);
* `ang_D_S1`: `intAngle g n = gamma` (at `S_1`); `ang_D_Q1`: `intAngle g (n+1) = 2 pi - gamma` (`= 2 delta + gamma`, at `Q_1`); `ang_D_QK`: `intAngle g (n+2) = gamma` (at `Q_{K+1}`);
  `ang_D_S`: `intAngle g (n+j) = pi + gamma` (`= delta + 2 gamma`) for `3 <= j <= 2h+1` (at `S_3 .. S_K`); `ang_D_S2`: `intAngle g (n+2h+2) = gamma` (at `S_2`).
-/

namespace Erdos634.Draft.Wk64

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk50 Erdos634.Draft.Wk51 Erdos634.Draft.Wk53
open Erdos634.Draft.Wk52 (nx fin_cast_val)
open Erdos634.Draft.Wk61 (extVL extL_lt extL_chain nxL_lt nxL_last)
open Erdos634.Draft.Wk62 Erdos634.Draft.Wk63 Real

section
variable {n : ℕ} [NeZero n] {M : ℕ} (P : SimpleLoop n) (hn3 : 3 ≤ n) (W : ℕ → Plane)
  (g : Fin (n + M + 2) → Plane) (hg : ∀ j : Fin (n + M + 2), g j = extVL P W j.val)

include hn3 hg in
theorem angL_key_gen (k' : ℕ) (hk' : k' < n + M + 2) :
    intAngle g ⟨k', hk'⟩ = intAngle3 (extVL P W (if k' = 0 then n + M + 2 - 1 else k' - 1))
      (extVL P W k') (extVL P W (nx (n + M + 2) k')) := by
  have hgf : g = fun i : Fin (n + M + 2) => extVL P W i.val := funext hg
  rw [hgf]
  exact intAngle_nat (by omega) _ ⟨k', hk'⟩

include hn3 hg in
theorem ang_old_gen {u : Plane} (O : Plane) {d xa xb : ℝ} (hd : 0 < d)
    (hv0 : vNP P n = fpt O u (-d) 0) (hvn : vNP P (n - 1) = fpt O u d 0)
    (hxb : -d < xb) (hxa : xa < d) (hW0 : W 0 = fpt O u xa 0) (hWl : W (M + 1) = fpt O u xb 0)
    {i : ℕ} (hi : i < n) : intAngle g ⟨i, by omega⟩ = intAngle P.v ⟨i, hi⟩ := by
  rw [angL_key_gen P hn3 W g hg i (by omega), Erdos634.Draft.Wk53.intAngle_P_nat P hi]
  rcases (by omega : i = 0 ∨ i = n - 1 ∨ (1 ≤ i ∧ i + 2 ≤ n)) with h0 | h1 | ⟨h2, h3⟩
  · subst h0
    rw [if_pos rfl, if_pos rfl, show nx (n + M + 2) 0 = 1 by unfold nx; rw [if_pos (by omega)],
      show nx n 0 = 1 by unfold nx; rw [if_pos (by omega)], extL_lt P W (by omega : 0 < n),
      extL_lt P W (by omega : 1 < n), show n + M + 2 - 1 = n + (M + 1) by omega,
      extL_chain P W (M + 1), hWl, hvn, ← vNP_n0 P, hv0]
    refine intAngle3_ray (fpt O u d 0) (fpt O u (-d) 0) (vNP P 1) (fpt O u xb 0) (vNP P 1)
      (s := (d + xb) / (2 * d)) (t := 1) (div_pos (by linarith) (by positivity)) one_pos ?_ (by rw [one_smul])
    rw [fpt_sub, fpt_sub, smul_smul]
    congr 1
    field_simp
    ring
  · subst h1
    have hn1 : n - 1 ≠ 0 := by omega
    have c0 : extVL P W n = W 0 := extL_chain P W 0
    rw [if_neg hn1, if_neg hn1, show nx (n + M + 2) (n - 1) = n by unfold nx; rw [if_pos (by omega)]; omega,
      show nx n (n - 1) = 0 by unfold nx; rw [if_neg (by omega)], extL_lt P W (by omega : n - 1 - 1 < n),
      extL_lt P W (by omega : n - 1 < n), c0, hW0, hvn, ← vNP_n0 P, hv0]
    refine intAngle3_ray (vNP P (n - 1 - 1)) (fpt O u d 0) (fpt O u (-d) 0) (vNP P (n - 1 - 1))
      (fpt O u xa 0) (s := 1) (t := (d - xa) / (2 * d)) one_pos
      (div_pos (by linarith) (by positivity)) (by rw [one_smul]) ?_
    rw [fpt_sub, fpt_sub, smul_smul]
    congr 1
    field_simp
    ring
  · rw [if_neg (by omega), if_neg (by omega), show nx (n + M + 2) i = i + 1 by unfold nx; rw [if_pos (by omega)],
      show nx n i = i + 1 by unfold nx; rw [if_pos (by omega)], extL_lt P W (by omega : i - 1 < n),
      extL_lt P W (by omega : i < n), extL_lt P W (by omega : i + 1 < n)]

end

section
variable {n : ℕ} [NeZero n] {h : ℕ} {γ l c : ℝ} (H : DD h γ l c) {u : Plane} (hu : ‖u‖ = 1) (O : Plane)
  (P : SimpleLoop n) (hn3 : 3 ≤ n) {d : ℝ} (hv0 : vNP P n = fpt O u (-d) 0) (hvn : vNP P (n - 1) = fpt O u d 0)
  (Q : SimpleLoop (2 * h + 3))
  (hQ : Q.v = fun j : Fin (2 * h + 3) => fpt O u (vD h c l γ j.val).1 (vD h c l γ j.val).2)
  (g : Fin (n + (2 * h + 1) + 2) → Plane) (hg : ∀ j : Fin (n + (2 * h + 1) + 2), g j = extVL P (gW Q) j.val)

include hQ in
theorem vQ {i : ℕ} (hi : i < 2 * h + 3) : vNP Q i = fpt O u (vD h c l γ i).1 (vD h c l γ i).2 := by
  unfold vNP
  rw [congrFun hQ (i : Fin (2 * h + 3)), fin_cast_val hi]

include H hQ in
theorem gv_zero : gW Q 0 = fpt O u (Sv c l γ 0).1 (Sv c l γ 0).2 := by
  rw [gW_zero, vQ O Q hQ (i := 2 * h + 1 + 1) (by omega), show 2 * h + 1 + 1 = 2 * h + 2 from rfl, vD_S0 (by omega)]

include H hQ in
theorem gv_one : gW Q 1 = fpt O u (Qv c l γ 0).1 (Qv c l γ 0).2 := by
  unfold gW
  rw [show 2 * h + 1 + 1 - 1 = 2 * h + 1 by omega, vQ O Q hQ (by omega), vD_Q0 (by omega)]

include H hQ in
theorem gv_two : gW Q 2 = fpt O u (Qv c l γ (2 * h + 1)).1 (Qv c l γ (2 * h + 1)).2 := by
  have hh := H.hh
  unfold gW
  rw [show 2 * h + 1 + 1 - 2 = 2 * h by omega, vQ O Q hQ (by omega), vD_QK (by omega)]

include H hQ in
theorem gv_S {j : ℕ} (h3 : 3 ≤ j) (h4 : j ≤ 2 * h + 2) :
    gW Q j = fpt O u (Sv c l γ (2 * h + 3 - j)).1 (Sv c l γ (2 * h + 3 - j)).2 := by
  have hh := H.hh
  unfold gW
  rw [show 2 * h + 1 + 1 - j = (2 * h + 2 - j) by omega, vQ O Q hQ (by omega), vD_S (i := 2 * h + 2 - j) (by omega),
    show 2 * h + 2 - j + 1 = 2 * h + 3 - j by omega]

include H hu hn3 hv0 hvn hQ hg in
theorem ang_D_S1 (hxs : (Sv c l γ 0).1 < d) : intAngle g ⟨n, by omega⟩ = γ := by
  have hh := H.hh
  rw [angL_key_gen P hn3 (gW Q) g hg n (by omega), if_neg (by omega),
    nxL_lt (N := n + (2 * h + 1) + 2) (k := n) (by omega), extL_lt P (gW Q) (by omega : n - 1 < n), hvn]
  have c0 : extVL P (gW Q) n = gW Q 0 := extL_chain P (gW Q) 0
  have c1 : extVL P (gW Q) (n + 1) = gW Q 1 := extL_chain P (gW Q) 1
  rw [c0, c1, gv_zero H O Q hQ, gv_one H O Q hQ]
  exact corner_S1 H hu O hxs

include H hu hn3 hQ hg in
theorem ang_D_Q1 : intAngle g ⟨n + 1, by omega⟩ = 2 * Real.pi - γ := by
  have hh := H.hh
  rw [angL_key_gen P hn3 (gW Q) g hg (n + 1) (by omega), if_neg (by omega), Nat.add_sub_cancel,
    nxL_lt (N := n + (2 * h + 1) + 2) (k := n + 1) (by omega)]
  have c0 : extVL P (gW Q) n = gW Q 0 := extL_chain P (gW Q) 0
  have c1 : extVL P (gW Q) (n + 1) = gW Q 1 := extL_chain P (gW Q) 1
  have c2 : extVL P (gW Q) (n + 1 + 1) = gW Q 2 := extL_chain P (gW Q) 2
  rw [c0, c1, c2, gv_zero H O Q hQ, gv_one H O Q hQ, gv_two H O Q hQ]
  exact corner_Q1 H hu O

include H hu hn3 hQ hg in
theorem ang_D_QK : intAngle g ⟨n + 2, by omega⟩ = γ := by
  have hh := H.hh
  rw [angL_key_gen P hn3 (gW Q) g hg (n + 2) (by omega), if_neg (by omega), show n + 2 - 1 = n + 1 by omega,
    nxL_lt (N := n + (2 * h + 1) + 2) (k := n + 2) (by omega)]
  have c1 : extVL P (gW Q) (n + 1) = gW Q 1 := extL_chain P (gW Q) 1
  have c2 : extVL P (gW Q) (n + 2) = gW Q 2 := extL_chain P (gW Q) 2
  have c3 : extVL P (gW Q) (n + 2 + 1) = gW Q 3 := extL_chain P (gW Q) 3
  rw [c1, c2, c3, gv_one H O Q hQ, gv_two H O Q hQ, gv_S H O Q hQ (j := 3) le_rfl (by omega),
    show 2 * h + 3 - 3 = 2 * h by omega]
  exact corner_QK H hu O

include H hu hn3 hQ hg in
theorem ang_D_S {j : ℕ} (hj3 : 3 ≤ j) (hj : j ≤ 2 * h + 1) : intAngle g ⟨n + j, by omega⟩ = Real.pi + γ := by
  have hh := H.hh
  rw [angL_key_gen P hn3 (gW Q) g hg (n + j) (by omega), if_neg (by omega), show n + j - 1 = n + (j - 1) by omega,
    nxL_lt (N := n + (2 * h + 1) + 2) (k := n + j) (by omega), show n + j + 1 = n + (j + 1) by omega,
    extL_chain P (gW Q) (j - 1), extL_chain P (gW Q) j, extL_chain P (gW Q) (j + 1),
    gv_S H O Q hQ (j := j) hj3 (by omega), gv_S H O Q hQ (j := j + 1) (by omega) (by omega),
    show 2 * h + 3 - (j + 1) = (2 * h + 3 - j) - 1 by omega]
  rcases (by omega : j = 3 ∨ 4 ≤ j) with e | e
  · subst e
    rw [show (3 : ℕ) - 1 = 2 from rfl, gv_two H O Q hQ, show 2 * h + 3 - 3 = 2 * h by omega]
    exact corner_Stop H hu O
  · rw [gv_S H O Q hQ (j := j - 1) (by omega) (by omega), show 2 * h + 3 - (j - 1) = (2 * h + 3 - j) + 1 by omega]
    exact corner_S H hu O (M := 2 * h + 3 - j) (by omega)

include H hu hn3 hv0 hQ hg in
theorem ang_D_S2 (hxs : -d < (Sv c l γ 1).1) : intAngle g ⟨n + 2 * h + 2, by omega⟩ = γ := by
  have hh := H.hh
  rw [angL_key_gen P hn3 (gW Q) g hg (n + 2 * h + 2) (by omega), if_neg (by omega)]
  have hl : nx (n + (2 * h + 1) + 2) (n + 2 * h + 2) = 0 := by unfold nx; rw [if_neg (by omega)]
  rw [hl, show n + 2 * h + 2 - 1 = n + (2 * h + 1) by omega, extL_chain P (gW Q) (2 * h + 1),
    show n + 2 * h + 2 = n + (2 * h + 2) by ring, extL_chain P (gW Q) (2 * h + 2),
    extL_lt P (gW Q) (by omega : 0 < n), ← vNP_n0, hv0, gv_S H O Q hQ (j := 2 * h + 1) (by omega) (by omega),
    gv_S H O Q hQ (j := 2 * h + 2) (by omega) le_rfl, show 2 * h + 3 - (2 * h + 1) = 2 by omega,
    show 2 * h + 3 - (2 * h + 2) = 1 by omega]
  exact corner_S2 H hu O hxs

end

end Erdos634.Draft.Wk64
