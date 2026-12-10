import Erdos634.Draft.Wk52J
import Erdos634.Draft.Wk49G
import Erdos634.Draft.Wk50F

/-!
# Wk52K: `SimpleNew`, hence the unconditional reduction `RedHyp'` and DCG 19 Lemma 7 (atom R5s closed; R7 assembly)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: Miklos Laczkovich, DCG 19 (1998) 411-425, Lemma 7 (the reduction along a side `V_i V_{i+1}`).
* **`simpleNew`**: `Wk51Q.SimpleNew gamma delta` for ALL `gamma, delta` (no hypothesis beyond the ones inside the statement): for `B : PolyA gamma delta`, `Std gamma delta`, `B.cl = false :: true :: y :: t`, for all large `m`
  the reduced polygon `newVF B m` is a `SimpleLoop` with `0 < shoe`.  Large `m` = `m >= max (m1, m2, 1)` (`m1` from `exists_small_c` with `c = 12`, `m2` from `redOK_of_large`).
* **`redHyp'`** : `Wk49D.RedHyp' gamma delta`;  **`lemma7`**: `Wk48E.Lemma7Stmt gamma delta` (counterclockwise);  **`lemma7_both`**: ccw and cw (`Wk49F.lemma7_cw`) -- unconditional.
* Witnesses: `lskew_simple` (the standing witness `Wk49E.lskewA`, a skew L-hexagon with a reflex vertex, side `V_0V_1`: the reduced polygon is a `SimpleLoop` with positive shoelace sum for all large `m`, with
  `RedOK` and the class sequence `(1 0)^m ++ [0,1,0,1]` of `Wk50.lskew_reduction`); `lskew_lemma7` (the `Lemma7Stmt` conclusion on the admissible `Lskew`).
-/

namespace Erdos634.Draft.Wk52

open scoped Classical RealInnerProductSpace Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk48B Erdos634.Draft.Wk49 Erdos634.Draft.Wk50
open Erdos634.Draft.Wk51
open Erdos634.Draft.Wk25Shoe (shoe)

theorem simpleNew (γ δ : ℝ) : SimpleNew γ δ := by
  intro B y t hStd hcl
  obtain ⟨M, hN⟩ : ∃ M, B.N = M + 3 := ⟨B.N - 3, by have := four_le B; omega⟩
  have hM : 0 < M := by have := four_le B; omega
  obtain ⟨m1, hm1⟩ := exists_small_c B hN (c := 12) (by norm_num)
  obtain ⟨m2, hm2, hR⟩ := redOK_of_large (B := B) (y := y) (t := t) hStd hcl
  refine ⟨max (max m1 m2) 1, le_max_right _ _, fun m hm => ?_⟩
  have hm1' : m1 ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hm)
  have hm2' : m2 ≤ m := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hm)
  have hm0 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have H : RedOK B y t m := hR m hm2'
  have hS12 := hm1 m hm1' hm0
  have hl : 0 < ell B m := ell_pos H
  have hS6 : SmallOK B m M := fun z ⟨p, hp, hd⟩ => hS12 z ⟨p, hp, by linarith⟩
  obtain ⟨P, hP⟩ := simple_newVF H hN hS6
  exact ⟨P, hP, shoe_newVF_pos H hN hM hS12 P hP⟩

/-- the reduction of DCG 19 Lemma 7, unconditional -/
theorem redHyp' (γ δ : ℝ) : RedHyp' γ δ := redHyp'_of_simple (simpleNew γ δ)

/-- **DCG 19 Lemma 7** (counterclockwise listing), unconditional -/
theorem lemma7 (γ δ : ℝ) : Lemma7Stmt γ δ := lemma7_of_red (redHyp' γ δ)

/-- **DCG 19 Lemma 7**, both orientations, unconditional -/
theorem lemma7_both (γ δ : ℝ) : Lemma7Stmt γ δ ∧ Lemma7StmtCW γ δ := Wk49.lemma7_both (redHyp' γ δ)

/-- witness: the reduced skew L-hexagon is a simple counterclockwise polygon for all large `m` -/
theorem lskew_simple : ∃ m0 : ℕ, 1 ≤ m0 ∧ ∀ m, m0 ≤ m →
    ∃ P : SimpleLoop (nn Wk49.lskewA m), P.v = newVF Wk49.lskewA m ∧ 0 < shoe P.v := by
  have := simpleNew Wk49.gL Wk49.dL Wk49.lskewA false [true, false, true] Wk49.std_L (by rw [Wk49.lskew_cl])
  exact this

/-- witness: Lemma 7 on the admissible skew L-hexagon -/
theorem lskew_lemma7 : ∃ k, Wk38.TrapDec Wk49.gL Wk49.dL (loopRegion Wk49.Lskew) k :=
  lemma7 Wk49.gL Wk49.dL Wk49.gL_pos Wk49.std_L.2.1 Wk49.std_L.2.2.1 Wk49.std_L.2.2.2 Wk49.lskewA

end Erdos634.Draft.Wk52
