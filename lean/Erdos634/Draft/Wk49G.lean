import Erdos634.Draft.Wk49E
import Erdos634.Draft.Wk49F

/-!
# Wk49G: witness and controls for `AdmCW` and `Adm`

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
* `intAngleCW_rev`: `intAngleCW (revLoop P).v j = intAngle P.v (-j)`.
* `Lskew_rev_admCW`: the reversed skew L-hexagon is an admissible CLOCKWISE polygon (so `PolyACW` is inhabited); `Lskew_rev_trapDec`: its region is decomposed (via `base_hyp` and `loopRegion_rev`).
* `not_adm_right`: negative control, `Adm (pi/2) (pi/2) Lskew` is false (the angles of the witness are not right angles): the hypotheses are not trivially satisfied by every loop.
-/

namespace Erdos634.Draft.Wk49

open scoped Classical
open Erdos634.Geometry Erdos634.Draft.Wk48 Erdos634.Draft.Wk48B Erdos634.Draft.Wk38 Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E
open Erdos634.Draft.Wk25Shoe (shoe)

theorem intAngleCW_rev {n : ℕ} [NeZero n] (P : SimpleLoop n) (j : Fin n) :
    intAngleCW (revLoop P).v j = intAngle P.v (-j) := by
  have e1 : -(j - 1) = -j + 1 := by abel
  have e2 : -(j + 1) = -j - 1 := by abel
  show (if oriP (P.v (-(j - 1))) (P.v (-j)) (P.v (-(j + 1))) ≤ 0 then cornerAngle (P.v (-(j - 1))) (P.v (-j)) (P.v (-(j + 1)))
      else 2 * Real.pi - cornerAngle (P.v (-(j - 1))) (P.v (-j)) (P.v (-(j + 1)))) = _
  rw [e1, e2]
  unfold intAngle
  have hc : cornerAngle (P.v (-j + 1)) (P.v (-j)) (P.v (-j - 1)) = cornerAngle (P.v (-j - 1)) (P.v (-j)) (P.v (-j + 1)) :=
    EuclideanGeometry.angle_comm _ _ _
  have ho : oriP (P.v (-j + 1)) (P.v (-j)) (P.v (-j - 1)) = -oriP (P.v (-j - 1)) (P.v (-j)) (P.v (-j + 1)) :=
    oriP_swap _ _ _
  rw [hc, ho]
  by_cases h : 0 ≤ oriP (P.v (-j - 1)) (P.v (-j)) (P.v (-j + 1))
  · rw [if_pos h, if_pos (by linarith)]
  · rw [if_neg h, if_neg (by intro hh; apply h; linarith)]

theorem clsCW_rev {n : ℕ} [NeZero n] (δ : ℝ) (P : SimpleLoop n) (j : Fin n) :
    clsCW δ (revLoop P).v j = cls δ P.v (-j) := by
  unfold cls clsCW
  rw [intAngleCW_rev]

theorem Lskew_rev_admCW : AdmCW gL dL (revLoop Lskew) where
  cw := by
    have e : shoe (revLoop Lskew).v = - shoe Lskew.v := Erdos634.Draft.Wk25Shoe.shoe_rev Lskew.v
    rw [e, shoe_L]; norm_num
  ang := fun j => by
    rw [intAngleCW_rev]; exact Lskew_adm.ang (-j)
  half := by
    have := Lskew_adm.half
    refine Eq.trans (congrArg (· * 2) ?_) this
    refine Finset.card_bij (fun j _ => -j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rw [← clsCW_rev]; exact hj
    · intro a _ b _ hab; exact neg_injective hab
    · intro b hb
      refine ⟨-b, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      rw [clsCW_rev]; simpa using hb

noncomputable def lskewCW : PolyACW gL dL := ⟨6, inferInstance, revLoop Lskew, Lskew_rev_admCW⟩

theorem Lskew_rev_trapDec : ∃ k, TrapDec gL dL (loopRegion (revLoop Lskew)) k := by
  rw [Erdos634.Draft.Wk47I.loopRegion_rev]; exact lskew_trapDec

/-- negative control: the angles of the witness are not right angles, so `Adm (pi/2) (pi/2)` fails -/
theorem not_adm_right : ¬ Adm (Real.pi / 2) (Real.pi / 2) Lskew := by
  intro h
  have := h.ang 0
  rw [ang0] at this
  have g1 := gL_lt
  have g2 := gL_pos
  rcases this with h1 | h1 | h1 | h1 <;> linarith [Real.pi_pos]

end Erdos634.Draft.Wk49
