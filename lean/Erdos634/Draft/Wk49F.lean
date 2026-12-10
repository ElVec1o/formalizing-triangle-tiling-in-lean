import Erdos634.Draft.Wk49D
import Erdos634.Draft.Wk47I

/-!
# Wk49F: clockwise listings (DCG 19 Lemma 7, atom CW)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
The print's polygon is a geometric object, with its interior angles `delta_i`; `Wk48E.Adm` asks for a counterclockwise listing.  Here:
* `intAngleCW v j`: the interior angle of a CLOCKWISE listing (the interior is on the right: `cornerAngle` at a right turn, `2 pi - cornerAngle` at a left turn);
* `AdmCW`, `PolyACW`: the admissible class for clockwise listings (same four values, same `half` condition for the class bits);
* `intAngle_rev`: `intAngle (revLoop P).v j = intAngleCW P.v (-j)`;
* `lemma7cw_of_ccw`: `Lemma7Stmt gamma delta` for counterclockwise listings gives it for clockwise listings, by `Wk47I.loopRegion_rev`;
* `lemma7_both`: with `RedHyp'` (the only remaining geometric statement), Lemma 7 holds for admissible polygons listed in either orientation.
-/

namespace Erdos634.Draft.Wk49

open scoped Classical
open Erdos634.Geometry Erdos634.Draft.Wk48 Erdos634.Draft.Wk48B Erdos634.Draft.Wk38 Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E
open Erdos634.Draft.Wk25Shoe (shoe)

/-- interior angle of a clockwise listing -/
noncomputable def intAngleCW {n : ℕ} [NeZero n] (v : Fin n → Plane) (j : Fin n) : ℝ :=
  if oriP (v (j - 1)) (v j) (v (j + 1)) ≤ 0 then cornerAngle (v (j - 1)) (v j) (v (j + 1))
  else 2 * Real.pi - cornerAngle (v (j - 1)) (v j) (v (j + 1))

noncomputable def clsCW (δ : ℝ) {n : ℕ} [NeZero n] (v : Fin n → Plane) (j : Fin n) : Bool :=
  decide (intAngleCW v j = δ ∨ intAngleCW v j = δ + Real.pi)

/-- admissible clockwise polygon of Lemma 7 -/
structure AdmCW (γ δ : ℝ) {N : ℕ} [NeZero N] (P : SimpleLoop N) : Prop where
  cw : shoe P.v < 0
  ang : ∀ j, intAngleCW P.v j = γ ∨ intAngleCW P.v j = γ + Real.pi ∨ intAngleCW P.v j = δ ∨ intAngleCW P.v j = δ + Real.pi
  half : (Finset.univ.filter fun j => clsCW δ P.v j = false).card * 2 = N

structure PolyACW (γ δ : ℝ) where
  N : ℕ
  inst : NeZero N
  P : @SimpleLoop N inst
  adm : @AdmCW γ δ N inst P

attribute [instance] PolyACW.inst

theorem oriP_swap (a b c : Plane) : oriP c b a = -oriP a b c := by unfold oriP; ring

theorem intAngle_rev {n : ℕ} [NeZero n] (P : SimpleLoop n) (j : Fin n) :
    intAngle (revLoop P).v j = intAngleCW P.v (-j) := by
  have e1 : -(j - 1) = -j + 1 := by abel
  have e2 : -(j + 1) = -j - 1 := by abel
  show (if 0 ≤ oriP (P.v (-(j - 1))) (P.v (-j)) (P.v (-(j + 1))) then cornerAngle (P.v (-(j - 1))) (P.v (-j)) (P.v (-(j + 1)))
      else 2 * Real.pi - cornerAngle (P.v (-(j - 1))) (P.v (-j)) (P.v (-(j + 1)))) = _
  rw [e1, e2]
  unfold intAngleCW
  have hc : cornerAngle (P.v (-j + 1)) (P.v (-j)) (P.v (-j - 1)) = cornerAngle (P.v (-j - 1)) (P.v (-j)) (P.v (-j + 1)) :=
    EuclideanGeometry.angle_comm _ _ _
  have ho : oriP (P.v (-j + 1)) (P.v (-j)) (P.v (-j - 1)) = -oriP (P.v (-j - 1)) (P.v (-j)) (P.v (-j + 1)) :=
    oriP_swap _ _ _
  rw [hc, ho]
  by_cases h : oriP (P.v (-j - 1)) (P.v (-j)) (P.v (-j + 1)) ≤ 0
  · rw [if_pos h, if_pos (by linarith)]
  · rw [if_neg h, if_neg (by intro hh; apply h; linarith)]

theorem cls_rev {n : ℕ} [NeZero n] (δ : ℝ) (P : SimpleLoop n) (j : Fin n) :
    cls δ (revLoop P).v j = clsCW δ P.v (-j) := by
  unfold cls clsCW
  rw [intAngle_rev]

/-- Lemma 7 for clockwise listings from Lemma 7 for counterclockwise listings -/
def Lemma7StmtCW (γ δ : ℝ) : Prop :=
  0 < γ → 0 < δ → γ + δ = Real.pi → γ ≠ Real.pi / 2 → ∀ B : PolyACW γ δ, ∃ k, TrapDec γ δ (loopRegion B.P) k

theorem lemma7cw_of_ccw {γ δ : ℝ} (h : Lemma7Stmt γ δ) : Lemma7StmtCW γ δ := by
  intro hγ hδ hsum hne B
  let A : PolyA γ δ :=
    ⟨B.N, B.inst, revLoop B.P,
      { ccw := by
          have e : shoe (revLoop B.P).v = - shoe B.P.v := Erdos634.Draft.Wk25Shoe.shoe_rev B.P.v
          rw [e]; have := B.adm.cw; linarith
        ang := fun j => by
          rw [intAngle_rev]; exact B.adm.ang (-j)
        half := by
          have := B.adm.half
          refine Eq.trans (congrArg (· * 2) ?_) this
          refine Finset.card_bij (fun j _ => -j) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            rw [← cls_rev]; exact hj
          · intro a _ b _ hab; exact neg_injective hab
          · intro b hb
            refine ⟨-b, ?_, by simp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
            rw [cls_rev]; simpa using hb }⟩
  obtain ⟨k, hk⟩ := h hγ hδ hsum hne A
  exact ⟨k, by rwa [← Erdos634.Draft.Wk47I.loopRegion_rev B.P]⟩

/-- Lemma 7 for admissible polygons of either orientation, from `RedHyp'` alone -/
theorem lemma7_both {γ δ : ℝ} (hR : RedHyp' γ δ) : Lemma7Stmt γ δ ∧ Lemma7StmtCW γ δ :=
  ⟨lemma7_of_red hR, lemma7cw_of_ccw (lemma7_of_red hR)⟩

end Erdos634.Draft.Wk49
