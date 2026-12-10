import Erdos634.Draft.Wk64D

/-!
# Wk64E: the winding and shoelace identities of the spiral polygon `D` (atom T3-2c-b, part 3)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3, Case II.
For `DD h gamma l c`, a unit `u`, a point `O`, and the simple loop `P : SimpleLoop (2h+3)` of `Wk63.D_loop` (`P.v j = fpt O u (vD j)`):
* `tele'`: `Wk64B.tele` for `K = 2h+1 >= 3`;
* `Sseg_sub`: the segment `[Sp m, Sp (m+1)]` (`m + 2 <= K`) lies on the edges of `D`;
* **`shoe_D`**: `shoe P.v = sum_{m<K} shoe (Tq m).v` (the shoelace sum of `D` is the sum over the `k` trapezoids);
* **`wind_D`**: `windP P.v z = sum_{m<K} windP (Tq m).v z` for `z` off the edges of `D` and of all the trapezoids.
-/

namespace Erdos634.Draft.Wk64

open scoped Classical Fin.NatCast RealInnerProductSpace
open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk50 Erdos634.Draft.Wk51 Erdos634.Draft.Wk53
open Erdos634.Draft.Wk61 Erdos634.Draft.Wk63 Real FanDat
open Erdos634.Draft.Wk25Shoe (shoe cc cc_anti)
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)
open Erdos634.Draft.Wk52 (nx fin_val_succ)

theorem tele' {X : Type*} (Φ : X → X → ℝ) (K : ℕ) (hK : 3 ≤ K) (S Q : ℕ → X) (O : X)
    (hAn : ∀ m, 1 ≤ m → m < K → Φ O (Q m) + Φ (Q m) O = 0)
    (hSp : ∀ m, m + 2 ≤ K → Φ (S m) (Q (m + 1)) + Φ (Q (m + 1)) (S (m + 1)) = Φ (S m) (S (m + 1)))
    (hQ : Φ (Q K) O + Φ O (Q 0) = Φ (Q K) (Q 0)) :
    ∑ i ∈ Finset.range (K + 2), Φ (vDg S Q K i) (vDg S Q K (nx (K + 2) i)) =
      ∑ m ∈ Finset.range K, (Φ O (Q m) + Φ (Q m) (S m) + Φ (S m) (Q (m + 1)) + Φ (Q (m + 1)) O) := by
  obtain ⟨N, rfl⟩ : ∃ N, K = N + 2 := ⟨K - 2, by omega⟩
  exact tele Φ N S Q O (fun m h1 h2 => hAn m h1 h2) (fun m hm => hSp m (by omega)) hQ

section
variable {h : ℕ} {c l γ : ℝ} (H : DD h γ l c) {u : Plane} (hu : ‖u‖ = 1) (O : Plane)
variable (P : SimpleLoop (2 * h + 3))
  (hP : P.v = fun j : Fin (2 * h + 3) => fpt O u (vD h c l γ j.val).1 (vD h c l γ j.val).2)

include H hP in
theorem P_v (j : Fin (2 * h + 3)) : P.v j = vDg (Sp c l γ O u) (Qp c l γ O u) (2 * h + 1) j.val := by
  rw [hP]
  exact dpt_eq H O j.val

include H hP in
theorem Sseg_sub {m : ℕ} (hm : m + 2 ≤ 2 * h + 1) :
    segment ℝ (Sp c l γ O u m) (Sp c l γ O u (m + 1)) ⊆ edgeSetP P.v := by
  have hh := H.hh
  by_cases m0 : m = 0
  · subst m0
    let i : Fin (2 * h + 3) := ⟨2 * h + 2, by omega⟩
    have h1 : P.v i = Sp c l γ O u 0 := by
      rw [P_v H O P hP]
      exact vDg_S0 (by show 2 * h + 1 + 1 ≤ 2 * h + 2; omega)
    have hi1 : (i + 1).val = 0 := by
      rw [fin_val_succ (by omega)]
      exact nx_last' (by show 2 * h + 2 + 1 = 2 * h + 3; omega)
    have h2 : P.v (i + 1) = Sp c l γ O u 1 := by
      rw [P_v H O P hP, hi1]
      exact vDg_S (i := 0) (by omega)
    have := seg_sub_edge P.v i
    rw [h1, h2] at this
    exact this
  · let i : Fin (2 * h + 3) := ⟨m - 1, by omega⟩
    have h1 : P.v i = Sp c l γ O u m := by
      rw [P_v H O P hP]
      have := vDg_S (S := Sp c l γ O u) (Q := Qp c l γ O u) (K := 2 * h + 1) (i := m - 1) (by omega)
      rw [show m - 1 + 1 = m by omega] at this
      exact this
    have hi1 : (i + 1).val = m := by
      rw [fin_val_succ (by omega)]
      rw [nx_lt' (by show m - 1 + 1 < 2 * h + 3; omega)]
      show m - 1 + 1 = m
      omega
    have h2 : P.v (i + 1) = Sp c l γ O u (m + 1) := by
      rw [P_v H O P hP, hi1]
      exact vDg_S (i := m) (by omega)
    have := seg_sub_edge P.v i
    rw [h1, h2] at this
    exact this

include hu in
theorem seg_Tq0 (m : ℕ) : segment ℝ (Op l γ O u) (Qp c l γ O u m) ⊆ edgeSetP (Tq H hu O m).v := by
  have := seg_sub_edge (Tq H hu O m).v 0
  rw [show (0 : Fin 4) + 1 = 1 from rfl, Tq_v0 H hu O, Tq_v1 H hu O] at this
  exact this

include H hu hP in
theorem shoe_D : shoe P.v = ∑ m ∈ Finset.range (2 * h + 1), shoe (Tq H hu O m).v := by
  have hh := H.hh
  have hL : shoe P.v = ∑ k ∈ Finset.range (2 * h + 1 + 2),
      cc (vDg (Sp c l γ O u) (Qp c l γ O u) (2 * h + 1) k) (vDg (Sp c l γ O u) (Qp c l γ O u) (2 * h + 1) (nx (2 * h + 1 + 2) k)) := by
    unfold shoe
    exact sum_fin_range (by omega) cc P.v _ (P_v H O P hP)
  rw [hL]
  have hR : ∀ m ∈ Finset.range (2 * h + 1), shoe (Tq H hu O m).v =
      cc (Op l γ O u) (Qp c l γ O u m) + cc (Qp c l γ O u m) (Sp c l γ O u m) +
        cc (Sp c l γ O u m) (Qp c l γ O u (m + 1)) + cc (Qp c l γ O u (m + 1)) (Op l γ O u) := by
    intro m _
    unfold shoe
    exact sumTq H hu O cc m
  rw [Finset.sum_congr rfl hR]
  refine tele' cc (2 * h + 1) (by omega) _ _ _ ?_ ?_ ?_
  · intro m _ _
    have := cc_anti (Op l γ O u) (Qp c l γ O u m)
    linarith
  · intro m _
    exact cc_split (Qp_mem H O m)
  · have := cc_split (Qp_K_mem H (u := u) O)
    have h2 := cc_anti (Op l γ O u) (Qp c l γ O u (2 * h + 1))
    linarith

include H hu hP in
theorem wind_D {z : Plane} (hzD : z ∉ edgeSetP P.v) (hzT : ∀ m ∈ Finset.range (2 * h + 1), z ∉ edgeSetP (Tq H hu O m).v) :
    windP P.v z = ∑ m ∈ Finset.range (2 * h + 1), windP (Tq H hu O m).v z := by
  have hh := H.hh
  have h2π : (2 * Real.pi) ≠ 0 := by positivity
  apply mul_left_cancel₀ h2π
  rw [Finset.mul_sum]
  have hR : ∀ m ∈ Finset.range (2 * h + 1), 2 * Real.pi * windP (Tq H hu O m).v z =
      SP z (Op l γ O u) (Qp c l γ O u m) + SP z (Qp c l γ O u m) (Sp c l γ O u m) +
        SP z (Sp c l γ O u m) (Qp c l γ O u (m + 1)) + SP z (Qp c l γ O u (m + 1)) (Op l γ O u) := by
    intro m _
    rw [windP_eq_SP]
    exact sumTq H hu O (SP z) m
  rw [Finset.sum_congr rfl hR, windP_eq_SP, sum_fin_range (by omega) (SP z) P.v _ (P_v H O P hP)]
  have hQ0 : segment ℝ (Op l γ O u) (Qp c l γ O u (2 * h + 1)) ⊆ segment ℝ (Op l γ O u) (Qp c l γ O u 0) :=
    (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) (Qp_K_mem H (u := u) O)
  have hz0 : z ∉ segment ℝ (Op l γ O u) (Qp c l γ O u 0) := fun hz =>
    hzT 0 (Finset.mem_range.2 (by omega)) (seg_Tq0 H hu O 0 hz)
  refine tele' (SP z) (2 * h + 1) (by omega) _ _ _ ?_ ?_ ?_
  · intro m h1 h2
    exact SP_antisymm (fun hz => hzT m (Finset.mem_range.2 h2) (seg_Tq0 H hu O m hz))
  · intro m hm
    exact SP_split (Qp_mem H O m) (fun hz => hzD (Sseg_sub H O P hP hm hz))
  · have s1 := SP_split (Qp_K_mem H (u := u) O) hz0
    have s2 := SP_antisymm (a := Op l γ O u) (b := Qp c l γ O u (2 * h + 1)) (fun hz => hz0 (hQ0 hz))
    linarith

end

end Erdos634.Draft.Wk64
