import Erdos634.Draft.Wk62J
import Erdos634.Draft.Wk53Q

/-!
# Wk62K: DCG 19 Theorem 3, Case I: the region identity and the `TrapDec` transfer of the side surgery (atom T3-3d)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3, Case I.
**`trapDec_fan_surgery`**: for every counterclockwise `SimpleLoop n` `P` (`0 < shoe`) and every `FanDat k gamma l c`, `delta` arbitrary, there are a scale `s`, a side frame `(O, u, d)`, and a counterclockwise
simple loop `P'` on `v_0, ..., v_{n-1}, Q, o_k, ..., o_1, P_2` (the polygon `A'`: `A` minus the small fan polygon `C`) with `shoe P' = shoe P - s^2 shoe C > 0` such that
`TrapDec gamma delta (Reg P') j -> TrapDec gamma delta (Reg P) (j + k)` (the `k` trapezoids of `C`, `Wk61.fan_trapDec`; `Wk53.transfer_gen`).
`chain_edge_sub`: the chain edges are edges of the loop of `C`.
-/

namespace Erdos634.Draft.Wk62

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk50 Erdos634.Draft.Wk51 Erdos634.Draft.Wk53
open Erdos634.Draft.Wk25Shoe (shoe cc)
open Erdos634.Draft.Wk25W01Aux (W01)
open Erdos634.Draft.Wk38 (TrapDec)
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)
open Erdos634.Draft.Wk52 (inj_simple fin_val_succ)
open Erdos634.Draft.Wk61 Real FanDat

section
variable {k : ℕ} {γ l c : ℝ}

theorem chain_edge_sub (h : FanDat k γ l c) {u : Plane} (hu : ‖u‖ = 1) (O : Plane) {j : ℕ} (hj : j ≤ k) :
    segment ℝ (chainW h hu O j) (chainW h hu O (j + 1)) ⊆ edgeSetP (CL h hu O).v := by
  intro z hz
  unfold edgeSetP
  refine Set.mem_iUnion.mpr ⟨⟨k - j, by omega⟩, ?_⟩
  have h1 : (⟨k - j, by omega⟩ : Fin (k + 2)).val = k - j := rfl
  have h2 : ((⟨k - j, by omega⟩ : Fin (k + 2)) + 1).val = k - j + 1 := by
    rw [fin_val_succ (by omega)]
    unfold Erdos634.Draft.Wk52.nx
    rw [h1, if_pos (by omega)]
  rw [CL_v h hu O, CL_v h hu O, h1, h2]
  have e1 : k + 1 - (k - j) = j + 1 := by omega
  have e2 : k + 1 - (k - j + 1) = j := by omega
  rw [e1, e2, segment_symm]
  exact hz

end

section
variable {n : ℕ} [NeZero n] {k : ℕ} {γ l c : ℝ}

theorem trapDec_fan_surgery (P : SimpleLoop n) (hs : 0 < shoe P.v) (h : FanDat k γ l c) (δ : ℝ) :
    ∃ (s : ℝ) (hs0 : 0 < s) (u : Plane) (hu : ‖u‖ = 1) (O : Plane) (d : ℝ), 0 < d ∧
      vNP P n = fpt O u (-d) 0 ∧ vNP P (n - 1) = fpt O u d 0 ∧
      bb (s * c) (s * l) γ < d ∧ rho (s * c) (s * l) γ ^ k * bb (s * c) (s * l) γ < d ∧
      ∃ P' : SimpleLoop (n + k + 2), P'.v = (fun j : Fin (n + k + 2) =>
          Erdos634.Draft.Wk61.extVL P (chainW (scaleFD h hs0) hu O) j.val) ∧
        0 < shoe P'.v ∧ shoe P'.v = shoe P.v - s ^ 2 * AA c l γ k ∧
        ∀ j : ℕ, TrapDec γ δ (Reg P'.v) j → TrapDec γ δ (Reg P.v) (j + k) := by
  have hn3 := P.three_le
  set Sh := AA c l γ k with hSh
  have hSh0 : 0 ≤ |Sh| := abs_nonneg _
  set sm := min 1 (shoe P.v / (2 * (|Sh| + 1))) with hsm
  have hsmpos : 0 < sm := lt_min one_pos (by positivity)
  obtain ⟨s, hs0, u, hu, O, d, ρ0, hsle, hd, hρ0, hv0, hvn, hb, hrb, hρ, hBρ, P', hP'⟩ :=
    fan_surgery_exists P hs h sm hsmpos
  have h' := scaleFD h hs0
  have hg : ∀ j : Fin (n + k + 2), P'.v j = extVL P (chainW h' hu O) j.val := fun j => congrFun hP' j
  have hshoe : shoe P'.v = shoe P.v - s ^ 2 * Sh := by
    have := shoe_fan_surgery P hn3 h' hu O hv0 hvn P'.v hg
    rw [this, shoe_CL h' hu O, AA_scale c l γ hs0]
  have hs1 : s ≤ 1 := hsle.trans (min_le_left _ _)
  have hs2 : s ≤ shoe P.v / (2 * (|Sh| + 1)) := hsle.trans (min_le_right _ _)
  have hsmall : s ^ 2 * Sh < shoe P.v := by
    have h1 : s ^ 2 * Sh ≤ s * |Sh| := by
      have : s ^ 2 ≤ s := by nlinarith
      calc s ^ 2 * Sh ≤ s ^ 2 * |Sh| := mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
        _ ≤ s * |Sh| := mul_le_mul_of_nonneg_right this hSh0
    have h2 : s * (2 * (|Sh| + 1)) ≤ shoe P.v := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|Sh| + 1))).mp hs2
      exact this
    nlinarith
  have hccw' : 0 < shoe P'.v := by rw [hshoe]; linarith
  refine ⟨s, hs0, u, hu, O, d, hd, hv0, hvn, hb, hrb, P', hP', hccw', hshoe, ?_⟩
  intro j hj
  have hk3 := h.hk
  have hccwC : 0 < shoe (CL h' hu O).v := Erdos634.Draft.Wk45A.shoe_pos (fanC h' hu O)
  have hf : W01 P.v := Erdos634.Draft.Wk25ShoeW01.W01_of_shoe_pos hn3 P (inj_of_ccw P hs) hs
  have hg' : W01 P'.v := Erdos634.Draft.Wk25ShoeW01.W01_of_shoe_pos (by omega) P' (inj_simple P' (by omega)) hccw'
  have hh : W01 (CL h' hu O).v :=
    Erdos634.Draft.Wk25ShoeW01.W01_of_shoe_pos (by omega) (CL h' hu O) (inj_simple (CL h' hu O) (by omega)) hccwC
  have hsum : ∀ z, z ∉ edgeSetP P.v → z ∉ edgeSetP P'.v → z ∉ edgeSetP (CL h' hu O).v →
      windP P.v z = windP P'.v z + windP (CL h' hu O).v z := by
    intro z hz1 hz2 hz3
    refine wind_fan P hn3 h' hu O hd hv0 hvn hb hrb P'.v hg (fun hm => hz1 (side_sub_edge P hn3 hm)) ?_
    intro j' hj' hm
    exact hz3 (chain_edge_sub h' hu O hj' hm)
  have hreg : Reg (CL h' hu O).v = (fanC h' hu O).carrier := Erdos634.Draft.Wk45B.loopRegion_convLoop (fanC h' hu O)
  have h2 : TrapDec γ δ (Reg (CL h' hu O).v) k := by rw [hreg]; exact fan_trapDec h' hu O δ
  exact transfer_gen γ δ P.v P'.v (CL h' hu O).v hf hg' hh hsum hj h2

end

end Erdos634.Draft.Wk62
