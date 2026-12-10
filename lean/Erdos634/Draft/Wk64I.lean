import Erdos634.Draft.Wk64H
import Erdos634.Draft.Wk62K

/-!
# Wk64I: DCG 19 Theorem 3, Case II: the region and `TrapDec` transfer of the spiral surgery (atom T3-2c-d)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3, Case II.
* `gW_v`, `gedge_sub`: the chain `gW Q` is the loop `Q` read backwards; its edges are edges of `Q`;
* `AAD h c l gamma`: the shoelace sum of `D` in frame coordinates (`shoe_Q`: independent of the frame), `AAD_scale` (`s^2`), `AAD_pos`;
* **`trapDec_D_surgery`**: for every counterclockwise `SimpleLoop P` and `DD h gamma l c` there are a side frame, a scale `s`, the simple loop `Q` of the scaled `D` and the simple loop `P'`
  on `v_0, ..., v_{n-1}, w_0 = S_1, ..., w_{k+1} = S_2` (the polygon `A'`: `A` minus the small spiral polygon `D` on the side `[v_{n-1}, v_0]`) with `shoe P' = shoe P - s^2 AAD > 0` such that
  `TrapDec (Reg P') j -> TrapDec (Reg P) (j + k)` (`k = 2h+1`).
-/

namespace Erdos634.Draft.Wk64

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk50 Erdos634.Draft.Wk51 Erdos634.Draft.Wk53
open Erdos634.Draft.Wk61 Erdos634.Draft.Wk62 Erdos634.Draft.Wk63 Real FanDat
open Erdos634.Draft.Wk25Shoe (shoe cc)
open Erdos634.Draft.Wk25W01Aux (W01)
open Erdos634.Draft.Wk38 (TrapDec)
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)
open Erdos634.Draft.Wk52 (nx fin_val_succ inj_simple)

section
variable {M : ℕ}

theorem gW_v (Q : SimpleLoop (M + 2)) (i : Fin (M + 2)) : Q.v i = gW Q (M + 1 - i.val) := by
  unfold gW
  have e : M + 1 - (M + 1 - i.val) = i.val := by have := i.isLt; omega
  rw [e]
  unfold vNP
  rw [Fin.cast_val_eq_self]

theorem gedge_sub (Q : SimpleLoop (M + 2)) {j : ℕ} (hj : j ≤ M) :
    segment ℝ (gW Q j) (gW Q (j + 1)) ⊆ edgeSetP Q.v := by
  intro z hz
  unfold edgeSetP
  refine Set.mem_iUnion.mpr ⟨⟨M - j, by omega⟩, ?_⟩
  have h1 : (⟨M - j, by omega⟩ : Fin (M + 2)).val = M - j := rfl
  have h2 : ((⟨M - j, by omega⟩ : Fin (M + 2)) + 1).val = M - j + 1 := by
    rw [fin_val_succ (by omega)]
    unfold nx
    rw [h1, if_pos (by omega)]
  rw [gW_v Q, gW_v Q, h1, h2]
  have e1 : M + 1 - (M - j) = j + 1 := by omega
  have e2 : M + 1 - (M - j + 1) = j := by omega
  rw [e1, e2, segment_symm]
  exact hz

end

section
variable {h : ℕ} {c l γ : ℝ}

/-- the shoelace sum of `D` in frame coordinates -/
noncomputable def AAD (h : ℕ) (c l γ : ℝ) : ℝ :=
  ∑ i : Fin (2 * h + 3), (((vD h c l γ i.val).2 - (vD h c l γ 0).2) * ((vD h c l γ (i + 1 : Fin (2 * h + 3)).val).1 - (vD h c l γ 0).1) -
    ((vD h c l γ i.val).1 - (vD h c l γ 0).1) * ((vD h c l γ (i + 1 : Fin (2 * h + 3)).val).2 - (vD h c l γ 0).2))

theorem shoe_Q {u : Plane} (hu : ‖u‖ = 1) (O : Plane) (Q : SimpleLoop (2 * h + 3))
    (hQ : Q.v = fun j : Fin (2 * h + 3) => fpt O u (vD h c l γ j.val).1 (vD h c l γ j.val).2) : shoe Q.v = AAD h c l γ := by
  rw [Erdos634.Draft.Wk45A.shoe_fan]
  unfold AAD
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [hQ]
  simp only [Fin.val_zero]
  rw [Erdos634.Draft.Wk51.oriP_fpt O u hu]

theorem AAD_scale {s : ℝ} (hs : 0 < s) (h : ℕ) (c l γ : ℝ) : AAD h (s * c) (s * l) γ = s ^ 2 * AAD h c l γ := by
  unfold AAD
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [vD_scale hs]
  ring

theorem AAD_pos (H : DD h γ l c) : 0 < AAD h c l γ := by
  have hu : ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : Plane)‖ = 1 := by simp
  obtain ⟨Q, hQ⟩ := D_loop H hu 0
  rw [← shoe_Q hu 0 Q hQ]
  exact D_shoe_pos H hu 0 Q hQ

end

section
variable {n : ℕ} [NeZero n] {h : ℕ} {γ l c : ℝ}

theorem trapDec_D_surgery (P : SimpleLoop n) (hs : 0 < shoe P.v) (H : DD h γ l c) (δ : ℝ) :
    ∃ (s : ℝ) (hs0 : 0 < s) (u : Plane) (hu : ‖u‖ = 1) (O : Plane) (d : ℝ) (Q : SimpleLoop (2 * h + 3))
      (P' : SimpleLoop (n + (2 * h + 1) + 2)), 0 < d ∧
      vNP P n = fpt O u (-d) 0 ∧ vNP P (n - 1) = fpt O u d 0 ∧
      Q.v = (fun j : Fin (2 * h + 3) => fpt O u (vD h (s * c) (s * l) γ j.val).1 (vD h (s * c) (s * l) γ j.val).2) ∧
      P'.v = (fun j : Fin (n + (2 * h + 1) + 2) => Erdos634.Draft.Wk61.extVL P (gW Q) j.val) ∧
      (∃ xa xb : ℝ, -d < xb ∧ xb < xa ∧ xa < d ∧ gW Q 0 = fpt O u xa 0 ∧ gW Q (2 * h + 1 + 1) = fpt O u xb 0 ∧
        xa = (Sv (s * c) (s * l) γ 0).1 ∧ xb = (Sv (s * c) (s * l) γ 1).1) ∧
      0 < shoe P'.v ∧ shoe P'.v = shoe P.v - s ^ 2 * AAD h c l γ ∧
      ∀ j : ℕ, TrapDec γ δ (Reg P'.v) j → TrapDec γ δ (Reg P.v) (j + (2 * h + 1)) := by
  have hn3 := P.three_le
  set Sh := AAD h c l γ with hSh
  have hSh0 : 0 ≤ |Sh| := abs_nonneg _
  set sm := min 1 (shoe P.v / (2 * (|Sh| + 1))) with hsm
  have hsmpos : 0 < sm := lt_min one_pos (by positivity)
  obtain ⟨s, hs0, u, hu, O, d, ρ0, Q, P', hsle, hd, hρ0, hv0, hvn, hρ, hBρ, hBd, hQ, hP'v, xa, xb, hxb, hxab, hxa, hQa, hQb, hxaS, hxbS⟩ :=
    D_surgery_exists P hs H sm hsmpos
  have Hs := DD_scale H hs0
  have hg : ∀ j : Fin (n + (2 * h + 1) + 2), P'.v j = Erdos634.Draft.Wk61.extVL P (gW Q) j.val := fun j => congrFun hP'v j
  have hW0 : gW Q 0 = fpt O u xa 0 := by rw [gW_zero]; exact hQa
  have hWl : gW Q (2 * h + 1 + 1) = fpt O u xb 0 := by rw [gW_last]; exact hQb
  have hv0' : vNP P 0 = fpt O u (-d) 0 := by rw [← vNP_n0, hv0]
  have m1 : gW Q 0 ∈ segment ℝ (vNP P (n - 1)) (vNP P 0) := by
    rw [hW0, hvn, hv0']; exact side_pt u O hd (abs_le.mpr ⟨by linarith, hxa.le⟩)
  have m2 : gW Q (2 * h + 1 + 1) ∈ segment ℝ (gW Q 0) (vNP P 0) := by
    rw [hWl, hW0, hv0']; exact seg_pt u O (by linarith) hxab.le
  have hQshoe : shoe Q.v = s ^ 2 * Sh := by
    rw [shoe_Q hu O Q hQ, AAD_scale hs0]
  have hshoe : shoe P'.v = shoe P.v - s ^ 2 * Sh := by
    have := shoe_extL hn3 P (M := 2 * h + 1) (gW Q) P'.v hg Q.v (fun i => gW_v Q i)
    have hb : cc (vNP P (n - 1)) (gW Q 0) + cc (gW Q 0) (gW Q (2 * h + 1 + 1)) + cc (gW Q (2 * h + 1 + 1)) (vNP P 0) -
        cc (vNP P (n - 1)) (vNP P 0) = 0 := by
      rw [hW0, hWl, hvn, hv0']
      simp only [Erdos634.Draft.Wk62.cc_line]
      ring
    rw [this, hb, hQshoe]
    ring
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
  refine ⟨s, hs0, u, hu, O, d, Q, P', hd, hv0, hvn, hQ, hP'v, ⟨xa, xb, hxb, hxab, hxa, hW0, hWl, hxaS, hxbS⟩, hccw', hshoe, ?_⟩
  intro j hj
  have hf : W01 P.v := Erdos634.Draft.Wk25ShoeW01.W01_of_shoe_pos hn3 P (inj_of_ccw P hs) hs
  have hg' : W01 P'.v := Erdos634.Draft.Wk25ShoeW01.W01_of_shoe_pos (by omega) P' (inj_simple P' (by omega)) hccw'
  have hh : W01 Q.v := D_W01 Hs hu O Q hQ
  have hsum : ∀ z, z ∉ edgeSetP P.v → z ∉ edgeSetP P'.v → z ∉ edgeSetP Q.v →
      windP P.v z = windP P'.v z + windP Q.v z := by
    intro z hz1 hz2 hz3
    exact wind_extL hn3 P (M := 2 * h + 1) (gW Q) P'.v hg Q.v (fun i => gW_v Q i) m1 m2
      (fun hm => hz1 (side_sub_edge P hn3 hm)) (fun j' hj' hm => hz3 (gedge_sub Q hj' hm))
  have h2 : TrapDec γ δ (Reg Q.v) (2 * h + 1) := D_trapDec Hs hu O Q hQ δ
  exact transfer_gen γ δ P.v P'.v Q.v hf hg' hh hsum hj h2

end

end Erdos634.Draft.Wk64
