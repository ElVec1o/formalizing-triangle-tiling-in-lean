import Erdos634.Draft.Wk50D2
import Erdos634.Draft.Wk48B3
import Erdos634.Draft.Wk49D

/-!
# Wk50E1: the vertex function of the reduced polygon `A'` and index bookkeeping (DCG 19 Lemma 7, atom R2)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
For an admissible `B` listed so that `V_0, V_1` is the side to be reduced and `m >= 1`, the reduced polygon `A'` has `n' = N + 2 m - 2` vertices
`U_1 = zig 0, ..., U_2 = zig (2m-1), V_2, ..., V_{N-1}` (`newV`):
* `eB B = V_1 - V_0`, `u = uDir (eB B) gamma`, `l = |e| / m`;
* `zig k = X_{k/2}` for even `k`, `W_{(k+1)/2}` for odd `k` (`2m` vertices, `U_1 ... U_2`);
* `newV k = zig k` for `k < 2m`, and `V_{k + 2 - 2m}` for `k >= 2m`.
`nx_val`, `pv_val` give the cyclic neighbours as natural numbers; `e_decomp` is `e = |e| (cos gamma u + sin gamma vv u)`.
-/

namespace Erdos634.Draft.Wk50

open scoped Classical RealInnerProductSpace Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk48B Erdos634.Draft.Wk49

/-- the side `V_1 - V_0` -/
noncomputable def eB {γ δ : ℝ} (B : PolyA γ δ) : Plane := B.P.v 1 - B.P.v 0

/-- the vertex `V_i` for a natural index -/
noncomputable def vN {γ δ : ℝ} (B : PolyA γ δ) (i : ℕ) : Plane := B.P.v (i : Fin B.N)

/-- the zig-zag `U_1 = zig 0, ..., U_2 = zig (2m - 1)` -/
noncomputable def zig (V0 u : Plane) (ℓ γ : ℝ) (k : ℕ) : Plane :=
  if k % 2 = 0 then zX V0 u ℓ γ (k / 2) else zW V0 u ℓ γ ((k + 1) / 2)

/-- the vertices of the reduced polygon -/
noncomputable def newV {γ δ : ℝ} (B : PolyA γ δ) (m : ℕ) (k : ℕ) : Plane :=
  if k < 2 * m then zig (B.P.v 0) (uDir (eB B) γ) (‖eB B‖ / m) γ k else vN B (k + 2 - 2 * m)

theorem fin_nx {n : ℕ} [NeZero n] (h : 2 ≤ n) (j : Fin n) :
    (j + 1).val = if j.val + 1 < n then j.val + 1 else 0 := by
  rw [Fin.val_add]
  have h1 : (1 : Fin n).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  rw [h1]
  split_ifs with h2
  · exact Nat.mod_eq_of_lt h2
  · have : j.val + 1 = n := by have := j.isLt; omega
    rw [this, Nat.mod_self]

theorem fin_pv {n : ℕ} [NeZero n] (h : 2 ≤ n) (j : Fin n) :
    (j - 1).val = if j.val = 0 then n - 1 else j.val - 1 := by
  have h1 := fin_nx h (j - 1)
  rw [sub_add_cancel] at h1
  have hk := (j - 1).isLt
  split_ifs with h2
  · rw [h2] at h1
    split_ifs at h1 <;> omega
  · split_ifs at h1 <;> omega

theorem blk_len (m : ℕ) : (blk false m).length = 2 * m := by
  induction m with
  | zero => simp [blk_zero]
  | succ m ih => rw [blk_succ, List.length_append, ih]; simp; ring

theorem blk_get (m k : ℕ) (hk : k < 2 * m) : (blk false m)[k]'(by rw [blk_len]; exact hk) = decide (k % 2 = 0) := by
  induction m generalizing k with
  | zero => omega
  | succ m ih =>
    have e : (blk false (m + 1))[k]'(by rw [blk_len]; exact hk) = ([true, false] ++ blk false m)[k]'(by simp [blk_len]; omega) :=
      List.getElem_of_eq (by rw [blk_succ]; simp) _
    rw [e]
    rcases Nat.lt_or_ge k 2 with h | h
    · interval_cases k <;> simp
    · rw [List.getElem_append_right (by simp; omega)]
      have := ih (k - 2) (by omega)
      have e2 : decide (k % 2 = 0) = decide ((k - 2) % 2 = 0) := by congr 1; simp only [eq_iff_iff]; omega
      rw [e2, ← this]
      rfl

theorem blk_get_ge (m : ℕ) (r : List Bool) (k : ℕ) (hk : 2 * m ≤ k) (hk2 : k - 2 * m < r.length) :
    (blk false m ++ r)[k]'(by rw [List.length_append, blk_len]; omega) = r[k - 2 * m] := by
  rw [List.getElem_append_right (by rw [blk_len]; omega)]
  simp only [blk_len]

theorem blk_get_lt (m : ℕ) (r : List Bool) (k : ℕ) (hk : k < 2 * m) :
    (blk false m ++ r)[k]'(by rw [List.length_append, blk_len]; omega) = decide (k % 2 = 0) := by
  rw [List.getElem_append_left (by rw [blk_len]; exact hk), blk_get m k hk]

theorem e_decomp {e : Plane} (he : e ≠ 0) (γ : ℝ) :
    e = ‖e‖ • (Real.cos γ • uDir e γ + Real.sin γ • vv (uDir e γ)) := by
  have hL : 0 < ‖e‖ := norm_pos_iff.mpr he
  have hn := norm_sq_eq e
  have hc := Real.cos_sq_add_sin_sq γ
  ext i; fin_cases i
  · simp only [Fin.zero_eta, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, uDir, vv_0, Jr_0, Jr_1]
    field_simp
    linear_combination (-(e 0)) * hc
  · simp only [Fin.mk_one, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, uDir, vv_1, Jr_0, Jr_1]
    field_simp
    linear_combination (-(e 1)) * hc

theorem cos_ne_zero_of_std {γ : ℝ} (h0 : 0 < γ) (h1 : γ < Real.pi) (hne : γ ≠ Real.pi / 2) : Real.cos γ ≠ 0 := by
  intro h
  apply hne
  apply Real.injOn_cos ⟨h0.le, h1.le⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩
  rw [h, Real.cos_pi_div_two]

end Erdos634.Draft.Wk50
