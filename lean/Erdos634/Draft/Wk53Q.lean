import Erdos634.Draft.Wk53P

/-!
# Wk53Q: the vertex deletion step `DelStep` at the vertex `0` (DCG 19 Lemma 8): the successor polygon `A'` and the transfer of `TrapDec`

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 8.
`delStep_core`: a counterclockwise `SimpleLoop P` with labels `(p, r)` (interior angle `p_j delta + r_j gamma`, `p_j != r_j`, `sum p = sum r`), `0 < gamma, delta`, `gamma + delta = pi`,
whose vertex `0` is undesirable with `r_0 < p_0`, has a successor `A' : PolyG gamma delta` (the loop `v_0, ..., v_{n-1}, X, Z, Y`, `n + 3` vertices) with `mu A' < mu`, and
`TrapDec (loopRegion A'.P) k -> TrapDec (loopRegion P) (k + 1)`.
-/

namespace Erdos634.Draft.Wk53

open scoped Classical RealInnerProductSpace Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk50 Erdos634.Draft.Wk51
open Erdos634.Draft.Wk52 (nx fin_val_succ inj_simple)
open Erdos634.Draft.Wk25Shoe (shoe cc)
open Erdos634.Draft.Wk25W01Aux (W01)
open Erdos634.Draft.Wk38 (TrapDec IsSymTrap)
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)

noncomputable def lnat {n : ℕ} (p : Fin n → ℕ) (k : ℕ) : ℕ := if h : k < n then p ⟨k, h⟩ else 0

theorem lnat_lt {n : ℕ} (p : Fin n → ℕ) {k : ℕ} (hk : k < n) : lnat p k = p ⟨k, hk⟩ := by unfold lnat; rw [dif_pos hk]

theorem lnat_zero {n : ℕ} [NeZero n] (p : Fin n → ℕ) : lnat p 0 = p 0 := by
  rw [lnat_lt p (Nat.pos_of_ne_zero (NeZero.ne n))]; congr 1

theorem sum_lnat {n : ℕ} (p : Fin n → ℕ) : ∑ k ∈ Finset.range n, lnat p k = ∑ j : Fin n, p j := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => lnat p k) n]
  exact Finset.sum_congr rfl (fun j _ => by rw [lnat_lt p j.isLt])

theorem mu_lnat {n : ℕ} (p r : Fin n → ℕ) :
    ∑ j : Fin n, (if Des (p j) (r j) then 0 else p j + r j) =
      ∑ k ∈ Finset.range n, (if Des (lnat p k) (lnat r k) then 0 else lnat p k + lnat r k) := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => if Des (lnat p k) (lnat r k) then 0 else lnat p k + lnat r k) n]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [lnat_lt p j.isLt, lnat_lt r j.isLt]

theorem delStep_core {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hs : γ + δ = Real.pi) {n : ℕ} [NeZero n] (P : SimpleLoop n)
    (hccw : 0 < shoe P.v) (p r : Fin n → ℕ) (hang : ∀ j, intAngle P.v j = (p j : ℝ) * δ + (r j : ℝ) * γ) (hpne : ∀ j, p j ≠ r j)
    (hbal : ∑ j, p j = ∑ j, r j) (hd : ¬ Des (p 0) (r 0)) (hlt : r 0 < p 0) :
    ∃ A' : PolyG γ δ, A'.mu < ∑ j : Fin n, (if Des (p j) (r j) then 0 else p j + r j) ∧
      ((∃ k, TrapDec γ δ (loopRegion A'.P) k) → ∃ k, TrapDec γ δ (loopRegion P) k) := by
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
  obtain ⟨a, c, hT, haD, hρa, hshoe⟩ := choose_params hD hρ hccw hδ hδ1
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
  refine ⟨A', ?_, ?_⟩
  · -- the measure drops
    have h1 : A'.mu = ∑ k ∈ Finset.range (n + 3), (if Des (pe n (lnat p) k) (re n (lnat r) k) then 0 else pe n (lnat p) k + re n (lnat r) k) := by
      unfold PolyG.mu
      exact Fin.sum_univ_eq_sum_range (fun k => if Des (pe n (lnat p) k) (re n (lnat r) k) then 0 else pe n (lnat p) k + re n (lnat r) k) (n + 3)
    rw [h1, mu_lnat]
    exact mu_drop n (by omega) (lnat p) (lnat r) hp1 hld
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
    have h2 : TrapDec γ δ (Reg (trapQ4 hu (vNP P 0) hT).v) 1 := by
      rw [hreg]; exact trapDec_single (isSymTrap_trapQ4 hu (vNP P 0) hT)
    exact ⟨k1 + 1, transfer_gen γ δ P.v P'.v (trapQ4 hu (vNP P 0) hT).v hf hg' hh hsum hk1 h2⟩

end Erdos634.Draft.Wk53
