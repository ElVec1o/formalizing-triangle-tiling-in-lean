import Erdos634.Draft.Wk48C
import Erdos634.Draft.Wk48A
import Erdos634.Draft.LaczFormalDCG19Ear55
import Erdos634.Draft.Wk25Shoe

/-!
# Wk48E: the interface of DCG 19 Lemma 7 (polygon class, angles, 0-1 sequence) and the reduction to two named geometric statements

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
Reading used (a definition choice, flagged): the polygon `A` is a `SimpleLoop`, listed counterclockwise (`0 < shoe`; the clockwise listing is the reversed loop and is
reduced to this one through `Wk47I.loopRegion_rev`, not done here); its angle `delta_i` at `V_i` is the interior angle in `(0, 2 pi)`:
`cornerAngle` at a left turn (`oriP >= 0`), `2 pi - cornerAngle` at a right turn.  `eps_i = 0` iff `delta_i ∈ {gamma, gamma + pi}`, `1` iff `delta_i ∈ {delta, delta + pi}`.
* `Adm gamma delta P`: ccw, every angle in the four values, exactly `N / 2` vertices of class 0 (the print's `n` of `2n`).
* `lemma7_of_hyps`: Lemma 7 (`∃ k, TrapDec ... (loopRegion P) k` for every admissible `P`) follows from exactly two geometric statements:
  `RedHyp` (one reduction along a side `(0,1)`, `m` large, with the reduced polygon admissible, its sequence the printed one and `TrapDec A' -> TrapDec A`) and
  `BaseHyp` (alternating sequence: two directions, parallelograms, Lemma 6).  The printed combinatorial induction is `Wk48C.lemma7_skeleton`.
-/

namespace Erdos634.Draft.Wk48

open scoped Classical
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk38 Erdos634.Draft.Wk48B
open Erdos634.Draft.Wk25Shoe (shoe)

/-- the interior angle of a counterclockwise loop at `v j`, in `(0, 2 pi)` away from straight and spike vertices -/
noncomputable def intAngle {n : ℕ} [NeZero n] (v : Fin n → Plane) (j : Fin n) : ℝ :=
  if 0 ≤ oriP (v (j - 1)) (v j) (v (j + 1)) then cornerAngle (v (j - 1)) (v j) (v (j + 1))
  else 2 * Real.pi - cornerAngle (v (j - 1)) (v j) (v (j + 1))

/-- class bit: `true` (= 1) iff the angle is `delta` or `delta + pi` -/
noncomputable def cls (δ : ℝ) {n : ℕ} [NeZero n] (v : Fin n → Plane) (j : Fin n) : Bool :=
  decide (intAngle v j = δ ∨ intAngle v j = δ + Real.pi)

/-- admissible polygon of Lemma 7 -/
structure Adm (γ δ : ℝ) {N : ℕ} [NeZero N] (P : SimpleLoop N) : Prop where
  ccw : 0 < shoe P.v
  ang : ∀ j, intAngle P.v j = γ ∨ intAngle P.v j = γ + Real.pi ∨ intAngle P.v j = δ ∨ intAngle P.v j = δ + Real.pi
  half : (Finset.univ.filter fun j => cls δ P.v j = false).card * 2 = N

/-- a polygon of the class, with its size -/
structure PolyA (γ δ : ℝ) where
  N : ℕ
  inst : NeZero N
  P : @SimpleLoop N inst
  adm : @Adm γ δ N inst P

attribute [instance] PolyA.inst

/-- the cyclic 0-1 sequence of the print -/
noncomputable def PolyA.cl {γ δ : ℝ} (A : PolyA γ δ) : List Bool := List.ofFn (cls δ A.P.v)

theorem count_eq_sum (b : Bool) : ∀ l : List Bool, l.count b = (l.map fun x => if x = b then 1 else 0).sum
  | [] => by simp
  | a :: l => by
    rw [List.count_cons, count_eq_sum b l]
    by_cases h : a = b <;> simp [h, add_comm]

theorem count_ofFn_eq {n : ℕ} (f : Fin n → Bool) (b : Bool) :
    (List.ofFn f).count b = (Finset.univ.filter fun j => f j = b).card := by
  rw [count_eq_sum, List.map_ofFn, List.sum_ofFn, Finset.card_filter]
  rfl

/-- the number of class-0 vertices is half the vertices, so the 0-1 sequence is balanced -/
theorem PolyA.bal {γ δ : ℝ} (A : PolyA γ δ) : Erdos634.Draft.Wk48B.bal A.cl := by
  have h := A.adm.half
  unfold Erdos634.Draft.Wk48B.bal PolyA.cl
  rw [count_ofFn_eq, count_ofFn_eq]
  have hc : (Finset.univ.filter fun j => cls δ A.P.v j = true).card +
      (Finset.univ.filter fun j => cls δ A.P.v j = false).card = A.N := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin A.N)))
      (fun j : Fin A.N => cls δ A.P.v j = true)
    simpa [Bool.not_eq_true] using this
  omega

/-- **Lemma 7 (printed statement, counterclockwise listing).**  An admissible polygon is decomposed into finitely many trapezoids. -/
def Lemma7Stmt (γ δ : ℝ) : Prop :=
  0 < γ → 0 < δ → γ + δ = Real.pi → γ ≠ Real.pi / 2 → ∀ A : PolyA γ δ, ∃ k, TrapDec γ δ (loopRegion A.P) k

/-- **RED**: one reduction along a side `V_i V_{i+1}` with `(eps_i, eps_{i+1}) = (0, 1)` (print: delete `m` congruent trapezoids; `m` large).
There are `m ≥ 1` and an admissible polygon `A'` whose cyclic sequence is `(1 0)^m` followed by the rest, and a decomposition of `A'` yields one of `A`. -/
def RedHyp (γ δ : ℝ) : Prop :=
  ∀ (A : PolyA γ δ) (y : Bool) (t : List Bool), A.cl.IsRotated (false :: true :: y :: t) →
    ∃ m, 1 ≤ m ∧ ∃ A' : PolyA γ δ, A'.cl.IsRotated (blk false m ++ (y :: t)) ∧
      ((∃ k, TrapDec γ δ (loopRegion A'.P) k) → ∃ k, TrapDec γ δ (loopRegion A.P) k)

/-- **BASE**: an admissible polygon with alternating 0-1 sequence (`n - k = 0`: two side directions) is decomposed into trapezoids (parallelograms + Lemma 6). -/
def BaseHyp (γ δ : ℝ) : Prop :=
  ∀ A : PolyA γ δ, cycE A.cl = 0 → ∃ k, TrapDec γ δ (loopRegion A.P) k

/-- Lemma 7 follows from the two named geometric statements (the printed `n - k` induction is `Wk48B.lemma7_skeleton`). -/
theorem lemma7_of_hyps {γ δ : ℝ} (hR : RedHyp γ δ) (hB : BaseHyp γ δ) : Lemma7Stmt γ δ := by
  intro _ _ _ _ A
  have := lemma7_skeleton (X := PolyA γ δ) PolyA.cl (fun A => ∃ k, TrapDec γ δ (loopRegion A.P) k)
    (fun A y t h => by
      obtain ⟨m, hm, A', h', hg⟩ := hR A y t h
      exact ⟨m, hm, A', h', hg⟩)
    (fun A _ h0 => hB A h0) A A.bal
  exact this

end Erdos634.Draft.Wk48
