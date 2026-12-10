import Erdos634.Draft.Wk51P
import Erdos634.Draft.Wk50F
import Erdos634.Draft.Wk50A

/-!
# Wk51Q: `RedHyp'` and Lemma 7 from the single statement `SimpleNew` (DCG 19 Lemma 7, atom R7, conditional form)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
`SimpleNew gamma delta` is the ONE statement of the reduction that is not yet proved (atom R5s): for an admissible `B` with `B.cl = false :: true :: y :: t` the reduced polygon `newVF B m`
is a simple, counterclockwise polygon (`SimpleLoop` with positive shoelace sum) for all large `m`.
`redHyp'_of_simple : SimpleNew gamma delta -> RedHyp' gamma delta` and `lemma7_of_simple` assemble everything proved in Wk50 (angles, 0-1 sequence, `half`, `RedOK` for large `m`) and
Wk51 (winding identity, clearance of the strip, region identity, `TrapDec` transfer).  It is a conditional: `SimpleNew` has to be proved (or its hypothesis exhibited: see `Wk51R`).
-/

namespace Erdos634.Draft.Wk51

open scoped Classical RealInnerProductSpace Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk48B Erdos634.Draft.Wk49 Erdos634.Draft.Wk50
open Erdos634.Draft.Wk25W01Aux (W01)
open Erdos634.Draft.Wk38 (TrapDec)
open Erdos634.Draft.Wk25Shoe (shoe)

/-- **R5s** (the one open statement): the reduced polygon is a simple counterclockwise polygon for all large `m` -/
def SimpleNew (γ δ : ℝ) : Prop :=
  ∀ (B : PolyA γ δ) (y : Bool) (t : List Bool), Std γ δ → B.cl = false :: true :: y :: t →
    ∃ m0 : ℕ, 1 ≤ m0 ∧ ∀ m, m0 ≤ m → ∃ P : SimpleLoop (nn B m), P.v = newVF B m ∧ 0 < shoe P.v

theorem redHyp'_of_simple {γ δ : ℝ} (hS : SimpleNew γ δ) : RedHyp' γ δ := by
  intro hStd A y t hrot
  obtain ⟨s, hs⟩ := exists_normalized A (false :: true :: y :: t) hrot
  set B := rotPoly A s with hB
  have hcl : B.cl = false :: true :: y :: t := hs
  obtain ⟨M, hN⟩ : ∃ M, B.N = M + 3 := ⟨B.N - 3, by have := four_le B; omega⟩
  obtain ⟨m0, hm0, hP⟩ := hS B y t hStd hcl
  obtain ⟨m1, hm1⟩ := exists_small B hN
  obtain ⟨m2, hm2, hR⟩ := redOK_of_large (B := B) (y := y) (t := t) hStd hcl
  set m := max (max m0 m1) m2 with hm
  have hmm0 : m0 ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
  have hmm1 : m1 ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
  have hmm2 : m2 ≤ m := le_max_right _ _
  have hm1' : 1 ≤ m := le_trans hm0 hmm0
  have H : RedOK B y t m := hR m hmm2
  have hSm : SmallOK B m M := hm1 m hmm1 hm1'
  obtain ⟨P, hPv, hccw⟩ := hP m hmm0
  have hadm : Adm γ δ P := by
    refine ⟨hccw, fun j => ?_, ?_⟩
    · rw [hPv]; exact newVF_ang_four H j
    · rw [hPv]; exact half_newVF H
  refine ⟨m, hm1', ⟨nn B m, inferInstance, P, hadm⟩, ?_, ?_⟩
  · show (List.ofFn (cls δ P.v)).IsRotated _
    rw [hPv, cl_newVF H]
  · rintro ⟨k, hk⟩
    have hWB : W01 B.P.v := Erdos634.Draft.Wk25ShoeW01.W01_of_shoe_pos B.P.three_le B.P (inj_gen B.P B.adm.ccw) B.adm.ccw
    have hWP : W01 P.v := Erdos634.Draft.Wk25ShoeW01.W01_of_shoe_pos P.three_le P (inj_gen P hccw) hccw
    rw [hPv] at hWP
    have hk' : TrapDec γ δ (Reg (newVF B m)) k := by
      have : loopRegion P = Reg (newVF B m) := by
        show Reg P.v = _
        rw [hPv]
      rw [← this]; exact hk
    have := transfer H hN hSm hWB hWP hk'
    refine ⟨k + m, ?_⟩
    have e : loopRegion A.P = Reg B.P.v := (rotPoly_region A s).symm
    rw [e]; exact this

theorem lemma7_of_simple {γ δ : ℝ} (hS : SimpleNew γ δ) : Lemma7Stmt γ δ :=
  lemma7_of_red (redHyp'_of_simple hS)

end Erdos634.Draft.Wk51
