import Mathlib
import Erdos634.Draft.Wk68E
import Erdos634.Draft.Wk53R

/-!
# Wk68F: rational small trapezoid parameters and rational edge lengths of the successor polygon (item 15b, atom R7, part 1)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich, DCG 19 (1998) 411-425, Lemma 8 (the small trapezoid at an undesirable vertex); DCG 48 (2012) p. 334-335.

The print's "small trapezoid" of Lemma 8 has base `a`, leg `c = a / (2 (|cos delta| + 1))`; `Wk53N.choose_params` takes `a = min (D/2, rho/4, 1, shoe/4)`, which is NOT commensurable with the polygon.
* `params_of_le`: the conclusions of `choose_params` for ANY `a` below the four bounds (so `a` may be rational).
* `choose_params_rat`: with `cos delta = rc` rational and a unit `u0 > 0`, there are rationals `qa, qc` such that `a = qa u0`, `c = qc u0` satisfy `TDat`, `a < D`, `a + 2c < rho` and the shoelace bound.
* `isRatTrap_trapQ4`: the deleted trapezoid `trapQ4` with `a = qa u0`, `c = qc u0` is an `IsRatTrap`.
* `ratSides_ext`: the successor loop `v_0 .. v_{n-1}, X, Z, Y` has all sides in `Q u0` once the four new sides are.
-/

namespace Erdos634.Draft.Wk68

open scoped Classical RealInnerProductSpace Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk50 Erdos634.Draft.Wk51
open Erdos634.Draft.Wk52 (nx fin_val_succ inj_simple)
open Erdos634.Draft.Wk38 (TrapDec IsSymTrap cotR trapCoords frImg)
open Erdos634.Draft.Wk53

theorem params_of_le {D ρ sh δ a : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < Real.pi) (hD0 : 0 < D) (hρ0 : 0 < ρ) (hsh : 0 < sh)
    (ha : 0 < a) (h1 : a ≤ D / 2) (h2 : a ≤ ρ / 4) (h3 : a ≤ 1) (h4 : a ≤ sh / 4) :
    TDat a (a / (2 * (|Real.cos δ| + 1))) δ ∧ a < D ∧ a + 2 * (a / (2 * (|Real.cos δ| + 1))) < ρ ∧
      (2 * a - 2 * ((a / (2 * (|Real.cos δ| + 1))) * Real.cos δ)) * ((a / (2 * (|Real.cos δ| + 1))) * Real.sin δ) < sh := by
  have hk1 : 1 ≤ |Real.cos δ| + 1 := by have := abs_nonneg (Real.cos δ); linarith
  set k := |Real.cos δ| + 1 with hk
  have hkpos : 0 < k := by linarith
  set c := a / (2 * k) with hc_def
  have hc : 0 < c := by positivity
  have hc2 : 2 * c * k = a := by rw [hc_def]; field_simp
  have hcle : c ≤ a / 2 := by nlinarith
  have hsin : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 hδ1
  have habs := le_abs_self (Real.cos δ)
  have hcos1 := Real.abs_cos_le_one δ
  have hsin1 := Real.sin_le_one δ
  have hct : 0 < a - 2 * c * Real.cos δ := by nlinarith
  refine ⟨⟨ha, hc, hsin, hct⟩, by linarith, by linarith, ?_⟩
  have e1 : 2 * a - 2 * (c * Real.cos δ) ≤ 3 * a := by
    have : -(c * Real.cos δ) ≤ c := by
      have := neg_abs_le (Real.cos δ)
      nlinarith
    nlinarith
  have e0 : 0 ≤ 2 * a - 2 * (c * Real.cos δ) := by nlinarith
  have e2 : c * Real.sin δ ≤ a / 2 := by nlinarith
  have e3 : 0 ≤ c * Real.sin δ := by positivity
  nlinarith [mul_le_mul e1 e2 e3 (by linarith)]

theorem choose_params_rat {D ρ sh δ u0 : ℝ} {rc : ℚ} (hu0 : 0 < u0) (hcos : Real.cos δ = rc) (hD : 0 < D) (hρ : 0 < ρ)
    (hsh : 0 < sh) (hδ0 : 0 < δ) (hδ1 : δ < Real.pi) :
    ∃ qa qc : ℚ, TDat ((qa : ℝ) * u0) ((qc : ℝ) * u0) δ ∧ (qa : ℝ) * u0 < D ∧ (qa : ℝ) * u0 + 2 * ((qc : ℝ) * u0) < ρ ∧
      (2 * ((qa : ℝ) * u0) - 2 * (((qc : ℝ) * u0) * Real.cos δ)) * (((qc : ℝ) * u0) * Real.sin δ) < sh := by
  set m0 := min (min (D / 2) (ρ / 4)) (min 1 (sh / 4)) with hm0
  have hm0pos : 0 < m0 := lt_min (lt_min (by linarith) (by linarith)) (lt_min one_pos (by linarith))
  obtain ⟨qa, hqa0, hqa1⟩ := exists_rat_btwn (show (0 : ℝ) < m0 / u0 by positivity)
  have hqa0' : (0 : ℝ) < qa := by exact_mod_cast hqa0
  have ha : 0 < (qa : ℝ) * u0 := by positivity
  have hale : (qa : ℝ) * u0 ≤ m0 := by
    have := (lt_div_iff₀ hu0).mp hqa1
    linarith
  have h1 : (qa : ℝ) * u0 ≤ D / 2 := le_trans hale (le_trans (min_le_left _ _) (min_le_left _ _))
  have h2 : (qa : ℝ) * u0 ≤ ρ / 4 := le_trans hale (le_trans (min_le_left _ _) (min_le_right _ _))
  have h3 : (qa : ℝ) * u0 ≤ 1 := le_trans hale (le_trans (min_le_right _ _) (min_le_left _ _))
  have h4 : (qa : ℝ) * u0 ≤ sh / 4 := le_trans hale (le_trans (min_le_right _ _) (min_le_right _ _))
  obtain ⟨hT, hD1, hρ1, hsh1⟩ := params_of_le hδ0 hδ1 hD hρ hsh ha h1 h2 h3 h4
  have hk : (2 * (|Real.cos δ| + 1)) = (((2 * (|rc| + 1) : ℚ)) : ℝ) := by rw [hcos]; push_cast; rfl
  have hcq : ((qa : ℝ) * u0) / (2 * (|Real.cos δ| + 1)) = (((qa / (2 * (|rc| + 1)) : ℚ) : ℝ)) * u0 := by
    rw [hk]
    have : ((2 * (|rc| + 1) : ℚ) : ℝ) ≠ 0 := by
      have : (0 : ℚ) < 2 * (|rc| + 1) := by positivity
      exact_mod_cast this.ne'
    push_cast at this ⊢
    field_simp
  refine ⟨qa, qa / (2 * (|rc| + 1)), ?_, hD1, ?_, ?_⟩
  · rw [← hcq]; exact hT
  · rw [← hcq]; exact hρ1
  · rw [← hcq]; exact hsh1

/-- the deleted trapezoid of `DelStep` with rational data is a rational trapezoid -/
theorem isRatTrap_trapQ4 {γ δ u0 : ℝ} {rc qa qc : ℚ} (hu0 : 0 < u0) (hcos : Real.cos δ = rc) {u : Plane} (hu : ‖u‖ = 1) (V : Plane)
    {a c : ℝ} (h : TDat a c δ) (ha : a = (qa : ℝ) * u0) (hc : c = (qc : ℝ) * u0) :
    IsRatTrap u0 γ δ (trapQ4 hu V h).carrier := by
  rw [trapQ4_carrier_eq hu V h]
  have hqc : 0 < qc := by
    have := h.hc; rw [hc] at this
    have h0 : (0 : ℝ) < qc := by
      by_contra hn; push Not at hn; nlinarith
    exact_mod_cast h0
  have hqa : 0 < qa := by
    have := h.ha; rw [ha] at this
    have h0 : (0 : ℝ) < qa := by
      by_contra hn; push Not at hn; nlinarith
    exact_mod_cast h0
  have hqt : 0 < qa - 2 * qc * rc := by
    have := h.ht
    rw [ha, hc, hcos] at this
    have h0 : (0 : ℝ) < ((qa - 2 * qc * rc : ℚ) : ℝ) * u0 := by push_cast; nlinarith
    have : (0 : ℝ) < ((qa - 2 * qc * rc : ℚ) : ℝ) := by
      by_contra hn; push Not at hn; nlinarith
    exact_mod_cast this
  rw [ha, hc]
  have := isRatTrap_mk (g := γ) (d := δ) (θ := δ) (rc := rc) (qb := qa) (ql := qc) (Or.inr rfl) hcos h.hs hu0 (O := V) (u := u) (v := vv u) hu
    (Erdos634.Draft.Wk53.norm_vv' hu) (Erdos634.Draft.Wk53.inner_u_vv hu) hqc hqa hqt
  exact this

/-- the successor loop `v_0 .. v_{n-1}, X, Z, Y` has all sides in `Q u0` -/
theorem ratSides_ext {u0 : ℝ} {n : ℕ} [NeZero n] (P : SimpleLoop n) (X Z Y : Plane) (P' : SimpleLoop (n + 3)) (hn3 : 3 ≤ n)
    (hg : ∀ j : Fin (n + 3), P'.v j = extV P X Z Y j.val) (hr : RatSides u0 P.v)
    (h1 : ∃ q : ℚ, ‖X - vNP P (n - 1)‖ = (q : ℝ) * u0) (h2 : ∃ q : ℚ, ‖Z - X‖ = (q : ℝ) * u0)
    (h3 : ∃ q : ℚ, ‖Y - Z‖ = (q : ℝ) * u0) (h4 : ∃ q : ℚ, ‖vNP P 0 - Y‖ = (q : ℝ) * u0) : RatSides u0 P'.v := by
  intro j
  have hv := fin_val_succ (n := n + 3) (by omega) j
  rw [hg (j + 1), hg j, hv]
  obtain ⟨k, hk⟩ := j
  simp only
  rcases (by omega : k + 1 < n ∨ k + 1 = n ∨ k = n ∨ k = n + 1 ∨ k = n + 2) with h | h | h | h | h
  · rw [nx_lt3 (n := n) (k := k) (by omega), ext_lt P X Z Y h, ext_lt P X Z Y (by omega : k < n), vNP_succ P k]
    have := hr (k : Fin n)
    unfold vNP
    exact this
  · have hk' : k = n - 1 := by omega
    rw [nx_lt3 (n := n) (k := k) (by omega), h, ext_n, ext_lt P X Z Y (by omega : k < n), hk']
    exact h1
  · subst h
    rw [nx_lt3 (n := k) (k := k) (by omega), ext_n, ext_n1]
    exact h2
  · subst h
    rw [nx_lt3 (n := n) (k := n + 1) (by omega), ext_n1, ext_n2]
    exact h3
  · subst h
    rw [nx_last3, ext_n2, ext_lt P X Z Y (by omega : 0 < n)]
    exact h4
end Erdos634.Draft.Wk68
