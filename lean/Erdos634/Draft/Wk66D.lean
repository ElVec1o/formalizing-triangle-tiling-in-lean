import Mathlib
import Erdos634.Draft.Wk66C
import Erdos634.Draft.Wk64I

/-!
# Wk66D: DCG 19 Theorem 3, the elongation case (atom T3-6b, part 4): deleting a small equilateral triangle from a side

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Theorem 3 (surgery on a side; Case I/II style).
`trapDec_tri_surgery`: for every counterclockwise `SimpleLoop P` there are a side frame `(O, u, d)` of the last side `[v_{n-1}, v_0]`, a side length `s > 0`, the loop `Q = convLoop (triB ..)` of the equilateral triangle
with base `[-s/2, s/2]` on the side line, and the simple loop `P' : SimpleLoop (n + 1 + 2)` on `v_0, ..., v_{n-1}, w_0 = (s/2, 0), w_1 = (0, sqrt 3 s / 2), w_2 = (-s/2, 0)` (`A` minus the triangle),
with `shoe P' = shoe P - sqrt 3 s^2 / 2 > 0` and `TrapDec (Reg P') j -> TrapDec (Reg P) (j + 3)` (the triangle is three trapezoids, `Wk66C.tri_trapDec`).
The proof is that of `Wk64.trapDec_D_surgery` (chain surgery `Wk64.chain_surgery_loop`, `Wk53.transfer_gen`) with the triangle instead of the spiral `D`.
-/

namespace Erdos634.Draft.Wk66

open scoped Classical Fin.NatCast RealInnerProductSpace
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk50 Erdos634.Draft.Wk51 Erdos634.Draft.Wk53
open Erdos634.Draft.Wk61 Erdos634.Draft.Wk62 Erdos634.Draft.Wk64 Real
open Erdos634.Draft.Wk25Shoe (shoe cc)
open Erdos634.Draft.Wk25W01Aux (W01)
open Erdos634.Draft.Wk38 (TrapDec)
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)
open Erdos634.Draft.Wk52 (nx fin_val_succ inj_simple)

section
variable {n : ℕ} [NeZero n]

theorem trapDec_tri_surgery (P : SimpleLoop n) (hs : 0 < shoe P.v) (δ : ℝ) :
    ∃ (s : ℝ) (hs0 : 0 < s) (u : Plane) (hu : ‖u‖ = 1) (O : Plane) (d : ℝ) (Q : SimpleLoop 3)
      (P' : SimpleLoop (n + 1 + 2)), 0 < d ∧ s < d ∧
      vNP P n = fpt O u (-d) 0 ∧ vNP P (n - 1) = fpt O u d 0 ∧
      Q.v = triV u O (-(s / 2)) s ∧
      P'.v = (fun j : Fin (n + 1 + 2) => Erdos634.Draft.Wk61.extVL P (gW Q) j.val) ∧
      gW Q 0 = fpt O u (s / 2) 0 ∧ gW Q 1 = fpt O u 0 (Real.sqrt 3 / 2 * s) ∧ gW Q 2 = fpt O u (-(s / 2)) 0 ∧
      0 < shoe P'.v ∧ shoe P'.v = shoe P.v - Real.sqrt 3 / 2 * s * s ∧
      ∀ j : ℕ, TrapDec (Real.pi / 3) δ (Reg P'.v) j → TrapDec (Real.pi / 3) δ (Reg P.v) (j + 3) := by
  have hn3 := P.three_le
  have hs3 := sq3_pos'
  have hss3 : Real.sqrt 3 < 2 := by nlinarith [sq3']
  obtain ⟨u, O, d, hu, hd, hv0, hvn⟩ := side_frame P hs
  obtain ⟨hOs, h1, h2⟩ := O_in_side P hu hd hv0 hvn
  obtain ⟨ρ0, hρ0, hρ⟩ := exists_clearance_at P hOs h1 h2
  set m := min ρ0 d with hm
  have hmpos : 0 < m := lt_min hρ0 hd
  have hmρ : m ≤ ρ0 := min_le_left _ _
  have hmd : m ≤ d := min_le_right _ _
  set s := min (m / 2) (min 1 (shoe P.v / 2)) with hsdef
  have hs0 : 0 < s := lt_min (by positivity) (lt_min one_pos (by positivity))
  have hs1 : s ≤ m / 2 := min_le_left _ _
  have hs2 : s ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hs3' : s ≤ shoe P.v / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set Q : SimpleLoop 3 := Erdos634.Draft.Wk45A.convLoop (triB hu O (-(s / 2)) s hs0) with hQdef
  have hQ : Q.v = triV u O (-(s / 2)) s := rfl
  have v0 : vNP Q 0 = fpt O u (-(s / 2)) 0 := by
    unfold vNP; rw [hQ]; simp [triV, triX, triY]
  have v1 : vNP Q 1 = fpt O u 0 (Real.sqrt 3 / 2 * s) := by
    unfold vNP; rw [hQ]; simp [triV, triX, triY]
  have v2 : vNP Q 2 = fpt O u (s / 2) 0 := by
    have : vNP Q 2 = triV u O (-(s / 2)) s 2 := by unfold vNP; rw [hQ]; rfl
    rw [this]; simp only [triV, triX, triY]
    simp
    congr 1; ring
  have hy0 : fy O u (vNP Q 0) = 0 := by rw [v0, fy_fpt hu]
  have hyM : fy O u (vNP Q (1 + 1)) = 0 := by
    show fy O u (vNP Q 2) = 0; rw [v2, fy_fpt hu]
  have hypos : ∀ i, 1 ≤ i → i ≤ 1 → 0 < fy O u (vNP Q i) := by
    intro i h1 h2
    obtain rfl : i = 1 := by omega
    rw [v1, fy_fpt hu]; positivity
  have hxlt : fx O u (vNP Q 0) < fx O u (vNP Q (1 + 1)) := by
    show fx O u (vNP Q 0) < fx O u (vNP Q 2)
    rw [v0, v2, fx_fpt hu, fx_fpt hu]; linarith
  have hxa : fx O u (vNP Q (1 + 1)) < d := by
    show fx O u (vNP Q 2) < d
    rw [v2, fx_fpt hu]; linarith
  have hxb : -d < fx O u (vNP Q 0) := by
    rw [v0, fx_fpt hu]; linarith
  have hBq : ∀ i, i ≤ 1 + 1 → ‖vNP Q i - O‖ ≤ s := by
    intro i hi
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi' with rfl | rfl | rfl
    · rw [v0]
      refine (norm_fpt_le hu O _ _).trans ?_
      rw [abs_neg, abs_of_pos (by positivity), abs_zero]; linarith
    · rw [v1]
      refine (norm_fpt_le hu O _ _).trans ?_
      rw [abs_zero, abs_of_pos (by positivity)]; nlinarith
    · rw [v2]
      refine (norm_fpt_le hu O _ _).trans ?_
      rw [abs_zero, abs_of_pos (by positivity)]; linarith
  have hP' := chain_surgery_loop P hn3 Q (M := 1) hu O hd hv0 hvn (ρ0 := ρ0) (B := s)
    hy0 hyM hypos hxlt hxa hxb hρ (by linarith) hBq
  obtain ⟨P', hP'v⟩ := hP'
  have hg : ∀ j : Fin (n + 1 + 2), P'.v j = Erdos634.Draft.Wk61.extVL P (gW Q) j.val := fun j => congrFun hP'v j
  have hW0 : gW Q 0 = fpt O u (s / 2) 0 := by rw [gW_zero]; exact v2
  have hW1 : gW Q 1 = fpt O u 0 (Real.sqrt 3 / 2 * s) := by
    have : gW Q 1 = vNP Q 1 := rfl
    rw [this]; exact v1
  have hWl : gW Q (1 + 1) = fpt O u (-(s / 2)) 0 := by rw [gW_last]; exact v0
  have hv0' : vNP P 0 = fpt O u (-d) 0 := by rw [← vNP_n0, hv0]
  have m1 : gW Q 0 ∈ segment ℝ (vNP P (n - 1)) (vNP P 0) := by
    rw [hW0, hvn, hv0']; exact side_pt u O hd (abs_le.mpr ⟨by linarith, by linarith⟩)
  have m2 : gW Q (1 + 1) ∈ segment ℝ (gW Q 0) (vNP P 0) := by
    rw [hWl, hW0, hv0']; exact seg_pt u O (by linarith) (by linarith)
  have hQshoe : shoe Q.v = Real.sqrt 3 / 2 * s * s := shoe_tri hu O (-(s / 2)) s hs0
  have hshoe : shoe P'.v = shoe P.v - Real.sqrt 3 / 2 * s * s := by
    have := shoe_extL hn3 P (M := 1) (gW Q) P'.v hg Q.v (fun i => gW_v Q i)
    have hb : cc (vNP P (n - 1)) (gW Q 0) + cc (gW Q 0) (gW Q (1 + 1)) + cc (gW Q (1 + 1)) (vNP P 0) -
        cc (vNP P (n - 1)) (vNP P 0) = 0 := by
      rw [hW0, hWl, hvn, hv0']
      simp only [Erdos634.Draft.Wk62.cc_line]
      ring
    rw [this, hb, hQshoe]
    ring
  have hsmall : Real.sqrt 3 / 2 * s * s < shoe P.v := by
    have a : s * s ≤ s := by nlinarith
    have b : Real.sqrt 3 / 2 * s * s < s * s := by nlinarith [mul_pos hs0 hs0]
    linarith
  have hccw' : 0 < shoe P'.v := by rw [hshoe]; linarith
  have hQpos : 0 < shoe Q.v := by rw [hQshoe]; positivity
  refine ⟨s, hs0, u, hu, O, d, Q, P', hd, by linarith, hv0, hvn, hQ, hP'v, hW0, hW1, hWl, hccw', hshoe, ?_⟩
  intro j hj
  have hf : W01 P.v := Erdos634.Draft.Wk25ShoeW01.W01_of_shoe_pos hn3 P (inj_of_ccw P hs) hs
  have hg' : W01 P'.v := Erdos634.Draft.Wk25ShoeW01.W01_of_shoe_pos (by omega) P' (inj_simple P' (by omega)) hccw'
  have hh : W01 Q.v := Erdos634.Draft.Wk25ShoeW01.W01_of_shoe_pos (by norm_num) Q (inj_of_ccw Q hQpos) hQpos
  have hsum : ∀ z, z ∉ edgeSetP P.v → z ∉ edgeSetP P'.v → z ∉ edgeSetP Q.v →
      windP P.v z = windP P'.v z + windP Q.v z := by
    intro z hz1 hz2 hz3
    exact wind_extL hn3 P (M := 1) (gW Q) P'.v hg Q.v (fun i => gW_v Q i) m1 m2
      (fun hm => hz1 (side_sub_edge P hn3 hm)) (fun j' hj' hm => hz3 (gedge_sub Q hj' hm))
  have h2 : TrapDec (Real.pi / 3) δ (Reg Q.v) 3 := by
    have e : Reg Q.v = (triB hu O (-(s / 2)) s hs0).carrier :=
      Erdos634.Draft.Wk45B.loopRegion_convLoop (triB hu O (-(s / 2)) s hs0)
    rw [e]
    exact tri_trapDec hu O (-(s / 2)) s hs0 δ
  exact transfer_gen (Real.pi / 3) δ P.v P'.v Q.v hf hg' hh hsum hj h2

end

end Erdos634.Draft.Wk66
