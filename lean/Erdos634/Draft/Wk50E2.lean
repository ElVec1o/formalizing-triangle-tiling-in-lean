import Erdos634.Draft.Wk50E1
import Erdos634.Draft.Wk49A2

/-!
# Wk50E2: the data of the side `V_0 V_1` of a normalised admissible polygon (DCG 19 Lemma 7, atoms R1/R3b glue)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
`RedOK` collects the hypotheses of one reduction: `Std gamma delta` (as in `Wk49D`), `B.cl = false :: true :: y :: t`, `1 <= m`, and the two clearance inequalities
(`b < |V_0 - V_{N-1}|` at a convex `V_0`, `b - 2 l cos gamma < |V_2 - V_1|` at a convex `V_1`; they hold for large `m`, atom R5).  `frame_data`:
* `c1`: the interior angle of `A'` at `U_1` is `delta` or `delta + pi` (class 1);
* `c2`: the interior angle at `U_2 = W_m` is `gamma` or `gamma + pi` (class 0);
* `c3`, `c4`: `U_1` lies on the open ray `V_{N-1} V_0` beyond `V_{N-1}` and `U_2` on the open ray `V_2 V_1` beyond `V_2` (positive multiples), so the corner angles at `V_{N-1}` and at `V_2` do not change.
-/

namespace Erdos634.Draft.Wk50

open scoped Classical RealInnerProductSpace Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk48B Erdos634.Draft.Wk49

/-- the hypotheses of one reduction along the side `V_0 V_1` with `m` trapezoids -/
structure RedOK {γ δ : ℝ} (B : PolyA γ δ) (y : Bool) (t : List Bool) (m : ℕ) : Prop where
  std : Std γ δ
  hcl : B.cl = false :: true :: y :: t
  hm : 1 ≤ m
  hb0 : intAngle B.P.v 0 = γ → bq (‖eB B‖ / m) γ < ‖B.P.v 0 - B.P.v (0 - 1)‖
  hb1 : intAngle B.P.v 1 = δ → bq (‖eB B‖ / m) γ - 2 * (‖eB B‖ / m) * Real.cos γ < ‖B.P.v (1 + 1) - B.P.v 1‖

theorem cls_zero {γ δ : ℝ} {B : PolyA γ δ} {y : Bool} {t : List Bool} (h : B.cl = false :: true :: y :: t) :
    cls δ B.P.v 0 = false ∧ cls δ B.P.v 1 = true := by
  have h3 : 3 ≤ B.N := B.P.three_le
  have a0 := congrArg (fun l => l[0]?) h
  have a1 := congrArg (fun l => l[1]?) h
  simp only [PolyA.cl, List.getElem?_ofFn] at a0 a1
  have hN0 : 0 < B.N := by omega
  have hN1 : 1 < B.N := by omega
  rw [dif_pos hN0] at a0
  rw [dif_pos hN1] at a1
  simp at a0 a1
  have e : (1 : Fin B.N) = ⟨1, hN1⟩ := Fin.ext (by rw [Fin.val_one']; exact Nat.mod_eq_of_lt hN1)
  rw [e]
  exact ⟨a0, a1⟩

theorem ang_false {γ δ : ℝ} {B : PolyA γ δ} {j : Fin B.N} (h : cls δ B.P.v j = false) :
    intAngle B.P.v j = γ ∨ intAngle B.P.v j = γ + Real.pi := by
  have := B.adm.ang j
  simp only [cls, decide_eq_false_iff_not, not_or] at h
  rcases this with h' | h' | h' | h'
  · exact Or.inl h'
  · exact Or.inr h'
  · exact absurd h' h.1
  · exact absurd h' h.2

theorem ang_true {γ δ : ℝ} {B : PolyA γ δ} {j : Fin B.N} (h : cls δ B.P.v j = true) :
    intAngle B.P.v j = δ ∨ intAngle B.P.v j = δ + Real.pi := by
  simpa [cls] using h

theorem side_ne_B {γ δ : ℝ} (B : PolyA γ δ) (i : Fin B.N) : B.P.v (i + 1) ≠ B.P.v i := by
  intro h
  exact succ_ne B.P.three_le i (inj_gen B.P B.adm.ccw h)

theorem vN_zero {γ δ : ℝ} (B : PolyA γ δ) : vN B B.N = B.P.v 0 := by
  unfold vN
  congr 1
  ext
  simp [Fin.val_natCast]

end Erdos634.Draft.Wk50
