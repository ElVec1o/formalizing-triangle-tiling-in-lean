import Mathlib
import Erdos634.Draft.Wk68F

/-!
# Wk68G: rational vertex deletion step of DCG 19 Lemma 8 (item 15b, atom R7, part 2)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich, DCG 19 (1998) 411-425, Lemma 8; DCG 48 (2012) p. 334-335 ("the construction of [3, Lemma 8] yields rational trapezoids").

`delStep_coreR` is `Wk53Q.delStep_core` (copied; every geometric lemma of Wk53 is reused) with
* the small trapezoid parameters `a = qa u0`, `c = qc u0` RATIONAL (`choose_params_rat`; the original `choose_params` takes `a = min (D/2, rho/4, 1, shoe/4)`, incommensurable with `A`),
* the extra conclusion `RatSides u0 A'.P.v` for the successor loop (`ratSides_ext`), and `TrapDecR` in place of `TrapDec`.
Hypotheses added: `0 < u0`, `cos delta = rc` rational, `RatSides u0 P.v`.
-/

namespace Erdos634.Draft.Wk68

open scoped Classical RealInnerProductSpace Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk50 Erdos634.Draft.Wk51
open Erdos634.Draft.Wk52 (nx fin_val_succ inj_simple)
open Erdos634.Draft.Wk25Shoe (shoe cc)
open Erdos634.Draft.Wk25W01Aux (W01)
open Erdos634.Draft.Wk38 (TrapDec IsSymTrap)
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)
open Erdos634.Draft.Wk53

theorem norm_comb_eq {u : Plane} (hu : ‖u‖ = 1) (x y s : ℝ) (hs : 0 ≤ s) (h : x ^ 2 + y ^ 2 = s ^ 2) :
    ‖x • u + y • vv u‖ = s :=
  (sq_eq_sq₀ (norm_nonneg _) hs).mp (by rw [norm_comb hu x y, h])

theorem D_rat {u0 : ℝ} {n : ℕ} [NeZero n] (hn3 : 3 ≤ n) (P : SimpleLoop n) {u : Plane} {D : ℝ} (hu : ‖u‖ = 1) (hD : 0 < D)
    (hpred : vNP P (n - 1) = fpt (vNP P 0) u D 0) (hrat : RatSides u0 P.v) (hu0 : 0 < u0) : ∃ q : ℚ, D = (q : ℝ) * u0 := by
  obtain ⟨q, hq⟩ := hrat ((n - 1 : ℕ) : Fin n)
  have e1 : P.v (((n - 1 : ℕ) : Fin n) + 1) = vNP P 0 := by
    rw [← vNP_succ P (n - 1), show n - 1 + 1 = n by omega, vNP_n0]
  have e2 : P.v ((n - 1 : ℕ) : Fin n) = vNP P (n - 1) := rfl
  rw [e1, e2, hpred] at hq
  have : ‖vNP P 0 - fpt (vNP P 0) u D 0‖ = D := by
    have e : vNP P 0 - fpt (vNP P 0) u D 0 = (-D) • u := by unfold fpt; module
    rw [e, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos hD]
  exact ⟨q, by rw [← this]; exact hq⟩

/-- the four new sides of the successor loop are rational -/
theorem ratSides_new {δ u0 : ℝ} (hu0 : 0 < u0) {rc : ℚ} (hcosδ : Real.cos δ = rc) {n : ℕ} [NeZero n] (hn3 : 3 ≤ n)
    (P : SimpleLoop n) (P' : SimpleLoop (n + 3)) {u : Plane} {D lam a c : ℝ} (hu : ‖u‖ = 1) (hD : 0 < D) (_hlam : 0 < lam)
    (hpred : vNP P (n - 1) = fpt (vNP P 0) u D 0) (hT : TDat a c δ) {qa qc : ℚ} (ha : a = (qa : ℝ) * u0) (hc : c = (qc : ℝ) * u0)
    (hg : ∀ j : Fin (n + 3), P'.v j = extV P (pX (vNP P 0) u a) (pZ (vNP P 0) u a c δ) (pY (vNP P 0) u c δ) j.val)
    (hrat : RatSides u0 P.v) : RatSides u0 P'.v := by
  obtain ⟨qD, hqD⟩ := D_rat hn3 P hu hD hpred hrat hu0
  have hc0 : 0 < c := hT.hc
  have hsc := Real.sin_sq_add_cos_sq δ
  have hX : pX (vNP P 0) u a - vNP P (n - 1) = (a - D) • u := by rw [hpred]; unfold pX fpt; module
  have hZX : pZ (vNP P 0) u a c δ - pX (vNP P 0) u a = (-(c * Real.cos δ)) • u + (c * Real.sin δ) • vv u := by
    unfold pZ pX fpt; module
  have hYZ : pY (vNP P 0) u c δ - pZ (vNP P 0) u a c δ = (2 * (c * Real.cos δ) - a) • u + (0 : ℝ) • vv u := by
    unfold pY pZ fpt; module
  have hVY : vNP P 0 - pY (vNP P 0) u c δ = (-(c * Real.cos δ)) • u + (-(c * Real.sin δ)) • vv u := by
    unfold pY fpt; module
  have hcc : (-(c * Real.cos δ)) ^ 2 + (c * Real.sin δ) ^ 2 = c ^ 2 := by
    rw [show (-(c * Real.cos δ)) ^ 2 + (c * Real.sin δ) ^ 2 = c ^ 2 * (Real.sin δ ^ 2 + Real.cos δ ^ 2) by ring, hsc, mul_one]
  have hcc' : (-(c * Real.cos δ)) ^ 2 + (-(c * Real.sin δ)) ^ 2 = c ^ 2 := by
    rw [show (-(c * Real.cos δ)) ^ 2 + (-(c * Real.sin δ)) ^ 2 = c ^ 2 * (Real.sin δ ^ 2 + Real.cos δ ^ 2) by ring, hsc, mul_one]
  refine ratSides_ext P _ _ _ P' hn3 hg hrat ?_ ?_ ?_ ?_
  · refine ⟨|qa - qD|, ?_⟩
    rw [hX, norm_smul, hu, mul_one, Real.norm_eq_abs, ha, hqD]
    push_cast
    rw [← sub_mul, abs_mul, abs_of_pos hu0]
  · refine ⟨qc, ?_⟩
    rw [hZX, norm_comb_eq hu _ _ c hc0.le hcc, hc]
  · refine ⟨qa - 2 * qc * rc, ?_⟩
    rw [hYZ, norm_comb_eq hu _ _ (a - 2 * c * Real.cos δ) hT.ht.le (by ring), ha, hc, hcosδ]
    push_cast; ring
  · refine ⟨qc, ?_⟩
    rw [hVY, norm_comb_eq hu _ _ c hc0.le hcc', hc]

theorem delStep_coreR {γ δ u0 : ℝ} (hu0 : 0 < u0) {rc : ℚ} (hcosδ : Real.cos δ = rc) (hγ : 0 < γ) (hδ : 0 < δ) (hs : γ + δ = Real.pi) {n : ℕ} [NeZero n] (P : SimpleLoop n)
    (hccw : 0 < shoe P.v) (hrat : RatSides u0 P.v) (p r : Fin n → ℕ) (hang : ∀ j, intAngle P.v j = (p j : ℝ) * δ + (r j : ℝ) * γ) (hpne : ∀ j, p j ≠ r j)
    (hbal : ∑ j, p j = ∑ j, r j) (hd : ¬ Des (p 0) (r 0)) (hlt : r 0 < p 0) :
    ∃ A' : PolyG γ δ, A'.mu < ∑ j : Fin n, (if Des (p j) (r j) then 0 else p j + r j) ∧ RatSides u0 A'.P.v ∧
      ((∃ k, TrapDecR u0 γ δ (loopRegion A'.P) k) → ∃ k, TrapDecR u0 γ δ (loopRegion P) k) := by
  have hn3 : 3 ≤ n := P.three_le
  have hδ1 : δ < Real.pi := by linarith
  obtain ⟨u, D, lam, hu, hD, hlam, hpred, hq, hα2⟩ := frame_data P hccw
  have hα : intAngle P.v 0 = (p 0 : ℝ) * δ + (r 0 : ℝ) * γ := hang 0
  have hp2 : 2 ≤ p 0 := by
    by_contra h
    push_neg at h
    exact hd (Or.inl ⟨by omega, by omega⟩)
  have hp2r : (2 : ℝ) ≤ (p 0 : ℝ) := by exact_mod_cast hp2
  have hr0 : (0 : ℝ) ≤ (r 0 : ℝ) := Nat.cast_nonneg _
  have hα0 : δ < intAngle P.v 0 := by rw [hα]; nlinarith
  obtain ⟨ρ, hρ, hρk⟩ := exists_clearance P hccw
  obtain ⟨a, c, hT, haD, hρa, hshoe, qa, qc, ha_eq, hc_eq⟩ : ∃ a c : ℝ, TDat a c δ ∧ a < D ∧ a + 2 * c < ρ ∧
      (2 * a - 2 * (c * Real.cos δ)) * (c * Real.sin δ) < shoe P.v ∧ ∃ qa qc : ℚ, a = (qa : ℝ) * u0 ∧ c = (qc : ℝ) * u0 := by
    obtain ⟨qa, qc, h1, h2, h3, h4⟩ := choose_params_rat hu0 hcosδ hD hρ hccw hδ hδ1
    exact ⟨_, _, h1, h2, h3, h4, qa, qc, rfl, rfl⟩
  obtain ⟨P', hP'⟩ := simple_after_del P hn3 hu hpred hlam hq hδ hδ1 hα0 hα2 hT haD hρk hρa
  have hg : ∀ j : Fin (n + 3), P'.v j = extV P (pX (vNP P 0) u a) (pZ (vNP P 0) u a c δ) (pY (vNP P 0) u c δ) j.val :=
    fun j => congrFun hP' j
  -- orientation
  have hsh : shoe P'.v = shoe P.v - (2 * a - 2 * (c * Real.cos δ)) * (c * Real.sin δ) := by
    have h1 := shoe_ext hn3 P (pX (vNP P 0) u a) (pZ (vNP P 0) u a c δ) (pY (vNP P 0) u c δ) P'.v hg
    have h2 := shoe_frame hu (vNP P 0) a c δ D
    rw [fpt_zero] at h2
    rw [hpred] at h1
    unfold pX pZ pY at h1
    rw [h1]
    linarith
  have hccw' : 0 < shoe P'.v := by rw [hsh]; linarith
  -- labels
  have hp1 : 1 ≤ lnat p 0 := by rw [lnat_zero p]; exact le_trans (by norm_num) hp2
  have hpne0 : lnat p 0 - 1 ≠ lnat r 0 := by
    rw [lnat_zero p, lnat_zero r]
    intro h
    have hr2 : r 0 ≤ 1 := by
      by_contra hr
      push_neg at hr
      have hr' : (2 : ℝ) ≤ (r 0 : ℝ) := by exact_mod_cast hr
      have hp' : (p 0 : ℝ) = (r 0 : ℝ) + 1 := by
        have : p 0 = r 0 + 1 := by omega
        rw [this]; push_cast; ring
      have : intAngle P.v 0 = (r 0 : ℝ) * Real.pi + δ := by rw [hα, hp']; nlinarith
      nlinarith [Real.pi_pos]
    exact hd (by
      rcases (by omega : r 0 = 0 ∨ r 0 = 1) with h0 | h0
      · exact absurd (by omega : p 0 = 1) (by omega)
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, h0⟩)))
  have hlne : ∀ k, k < n → lnat p k ≠ lnat r k := by
    intro k hk
    rw [lnat_lt p hk, lnat_lt r hk]; exact hpne ⟨k, hk⟩
  have hbal' : ∑ k ∈ Finset.range n, lnat p k = ∑ k ∈ Finset.range n, lnat r k := by
    rw [sum_lnat, sum_lnat]; exact hbal
  have hld : ¬ Des (lnat p 0) (lnat r 0) := by
    rw [lnat_zero p, lnat_zero r]; exact hd
  -- the angle equations
  have hpe0 : pe n (lnat p) 0 = p 0 - 1 := by unfold pe; rw [if_pos rfl, lnat_zero p]
  have hang' : ∀ j : Fin (n + 3), intAngle P'.v j = (pe n (lnat p) j.val : ℝ) * δ + (re n (lnat r) j.val : ℝ) * γ := by
    rintro ⟨k, hk⟩
    rcases (by omega : k = 0 ∨ (1 ≤ k ∧ k < n) ∨ k = n ∨ k = n + 1 ∨ k = n + 2) with h | h | h | h | h
    · subst h
      have e := angA_zero P hn3 hu hpred hq hlam hδ hδ1 hα0 hα2 hT haD P'.v hg
      show intAngle P'.v ⟨0, hk⟩ = _
      rw [e]
      have e1 : pe n (lnat p) 0 = p 0 - 1 := hpe0
      have e2 : re n (lnat r) 0 = r 0 := by unfold re; rw [if_pos (by omega), lnat_zero r]
      show _ = (pe n (lnat p) 0 : ℝ) * δ + (re n (lnat r) 0 : ℝ) * γ
      rw [e1, e2, Nat.cast_sub (by omega), hα]; push_cast; ring
    · obtain ⟨h1, h2⟩ := h
      have e := angA_old P hn3 hu hpred hq hlam hδ hδ1 hα0 hα2 hT haD P'.v hg h1 h2
      show intAngle P'.v ⟨k, hk⟩ = _
      rw [e, hang]
      have e1 : pe n (lnat p) k = p ⟨k, h2⟩ := by unfold pe; rw [if_neg (by omega), if_pos h2, lnat_lt p h2]
      have e2 : re n (lnat r) k = r ⟨k, h2⟩ := by unfold re; rw [if_pos h2, lnat_lt r h2]
      show _ = (pe n (lnat p) k : ℝ) * δ + (re n (lnat r) k : ℝ) * γ
      rw [e1, e2]
    · have h' : n = k := h.symm
      subst h'
      have e := angA_X P hn3 hu hpred hq hlam hδ hδ1 hα0 hα2 hT haD P'.v hg
      show intAngle P'.v ⟨n, hk⟩ = _
      rw [e]
      have e1 : pe n (lnat p) n = 0 := by unfold pe; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
      have e2 : re n (lnat r) n = 1 := by unfold re; rw [if_neg (by omega)]
      show _ = (pe n (lnat p) n : ℝ) * δ + (re n (lnat r) n : ℝ) * γ
      rw [e1, e2]; push_cast; linarith
    · subst h
      have e := angA_Z P hn3 hu hpred hq hlam hδ hδ1 hα0 hα2 hT haD P'.v hg
      show intAngle P'.v ⟨n + 1, hk⟩ = _
      rw [e]
      have e1 : pe n (lnat p) (n + 1) = 2 := by unfold pe; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      have e2 : re n (lnat r) (n + 1) = 1 := by unfold re; rw [if_neg (by omega)]
      show _ = (pe n (lnat p) (n + 1) : ℝ) * δ + (re n (lnat r) (n + 1) : ℝ) * γ
      rw [e1, e2]; push_cast; linarith
    · subst h
      have e := angA_Y P hn3 hu hpred hq hlam hδ hδ1 hα0 hα2 hT haD P'.v hg
      show intAngle P'.v ⟨n + 2, hk⟩ = _
      rw [e]
      have e1 : pe n (lnat p) (n + 2) = 2 := by unfold pe; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      have e2 : re n (lnat r) (n + 2) = 1 := by unfold re; rw [if_neg (by omega)]
      show _ = (pe n (lnat p) (n + 2) : ℝ) * δ + (re n (lnat r) (n + 2) : ℝ) * γ
      rw [e1, e2]; push_cast; linarith
  -- the polygon A'
  let A' : PolyG γ δ :=
    { N := n + 3
      inst := inferInstance
      P := P'
      ccw := hccw'
      p := fun j => pe n (lnat p) j.val
      r := fun j => re n (lnat r) j.val
      ang := hang'
      pne := fun j => pe_ne_re n (lnat p) (lnat r) hlne hpne0 (by omega) j.isLt
      bal := by
        rw [Fin.sum_univ_eq_sum_range (fun k => pe n (lnat p) k) (n + 3), Fin.sum_univ_eq_sum_range (fun k => re n (lnat r) k) (n + 3)]
        exact sum_pe_re n (by omega) (lnat p) (lnat r) hp1 hbal' }
  refine ⟨A', ?_, ?_, ?_⟩
  · -- the measure drops
    have h1 : A'.mu = ∑ k ∈ Finset.range (n + 3), (if Des (pe n (lnat p) k) (re n (lnat r) k) then 0 else pe n (lnat p) k + re n (lnat r) k) := by
      unfold PolyG.mu
      exact Fin.sum_univ_eq_sum_range (fun k => if Des (pe n (lnat p) k) (re n (lnat r) k) then 0 else pe n (lnat p) k + re n (lnat r) k) (n + 3)
    rw [h1, mu_lnat]
    exact mu_drop n (by omega) (lnat p) (lnat r) hp1 hld
  · -- the sides of A' are rational
    exact ratSides_new hu0 hcosδ hn3 P P' hu hD hlam hpred hT ha_eq hc_eq hg hrat
  · -- the region
    rintro ⟨k1, hk1⟩
    have hf : W01 P.v := Erdos634.Draft.Wk25ShoeW01.W01_of_shoe_pos hn3 P (inj_of_ccw P hccw) hccw
    have hg' : W01 P'.v := Erdos634.Draft.Wk25ShoeW01.W01_of_shoe_pos (by omega) P' (inj_simple P' (by omega)) hccw'
    have hh : W01 (trapQ4 hu (vNP P 0) hT).v := W01_trapQ4 hu (vNP P 0) hT
    have hsum : ∀ z, z ∉ edgeSetP P.v → z ∉ edgeSetP P'.v → z ∉ edgeSetP (trapQ4 hu (vNP P 0) hT).v →
        windP P.v z = windP P'.v z + windP (trapQ4 hu (vNP P 0) hT).v z := by
      intro z hz1 hz2 hz3
      refine wind_ext hn3 P (pX (vNP P 0) u a) (pZ (vNP P 0) u a c δ) (pY (vNP P 0) u c δ) P'.v hg (trapQ4 hu (vNP P 0) hT).v
        (trapQ4_v0 hu (vNP P 0) hT) (by rw [trapQ4_v1, fpt_zero]) (trapQ4_v2 hu (vNP P 0) hT) (trapQ4_v3 hu (vNP P 0) hT) ?_ ?_ ?_ ?_ ?_
      · have := X_mem_side (u := u) (vNP P 0) hT.ha haD
        rw [fpt_zero, ← hpred] at this
        exact this
      · exact fun h => hz1 (side_sub_edge P hn3 h)
      · intro h
        apply hz2
        rw [hP']
        apply edge_sub_ext P _ _ _ (k := n) (by omega)
        rw [nx_lt3 (by omega), ext_n, ext_n1]
        exact h
      · intro h
        apply hz2
        rw [hP']
        apply edge_sub_ext P _ _ _ (k := n + 1) (by omega)
        rw [nx_lt3 (by omega), ext_n1, ext_n2]
        exact h
      · intro h
        apply hz2
        rw [hP']
        apply edge_sub_ext P _ _ _ (k := n + 2) (by omega)
        rw [nx_last3, ext_n2, ext_lt _ _ _ _ (by omega : 0 < n)]
        exact h
    have hreg : Reg (trapQ4 hu (vNP P 0) hT).v = (trapQ4 hu (vNP P 0) hT).carrier :=
      Erdos634.Draft.Wk45B.loopRegion_convLoop (trapQ4 hu (vNP P 0) hT)
    have h2 : TrapDecR u0 γ δ (Reg (trapQ4 hu (vNP P 0) hT).v) 1 := by
      rw [hreg]; exact TrapDecR.single (isRatTrap_trapQ4 hu0 hcosδ hu (vNP P 0) hT ha_eq hc_eq)
    have hU : Reg P.v = Reg P'.v ∪ Reg (trapQ4 hu (vNP P 0) hT).v := Reg_union_gen P.v P'.v (trapQ4 hu (vNP P 0) hT).v hf hg' hh hsum
    have hfin : TrapDecR u0 γ δ (Reg P'.v ∪ Reg (trapQ4 hu (vNP P 0) hT).v) (k1 + 1) :=
      TrapDecR.union' hk1 h2 (Reg_disjoint_gen P.v P'.v (trapQ4 hu (vNP P 0) hT).v hf hg' hh hsum)
    rw [← hU] at hfin
    exact ⟨k1 + 1, hfin⟩


end Erdos634.Draft.Wk68
