import Erdos634.Draft.Wk62M
import Erdos634.Draft.Wk53Q
import Erdos634.Draft.Wk53R

/-!
# Wk62N: DCG 19 Theorem 3, Case I: unbalanced labelled polygons `PolyU` and the label extension of the successor (atom T3-4, part 1)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3, Case I.
* `PolyU gamma delta`: a counterclockwise `SimpleLoop` with labels `(p_j, r_j)`, `p_j != r_j`, `intAngle j = p_j delta + r_j gamma`, WITHOUT the balance `sum p = sum r` that `Wk53.PolyG` carries.
* `pext n p k`, `rext n r k`: the labels of the successor: `(0,1)` at `Q`, `(1,2)` at `o_k, .., o_1`, `(1,0)` at `P_2` appended to the old labels.
* `sum_pext`, `sum_rext`: `sum p' = sum p + (k + 1)` and `sum r' = sum r + (2 k + 1)`, so `Phi' = Phi - k`.
-/

namespace Erdos634.Draft.Wk62

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk53
open Erdos634.Draft.Wk25Shoe (shoe)

/-- a counterclockwise labelled polygon without the balance condition -/
structure PolyU (γ δ : ℝ) where
  N : ℕ
  inst : NeZero N
  P : @SimpleLoop N inst
  ccw : 0 < @shoe N inst P.v
  p : Fin N → ℕ
  r : Fin N → ℕ
  ang : ∀ j, @intAngle N inst P.v j = (p j : ℝ) * δ + (r j : ℝ) * γ
  pne : ∀ j, p j ≠ r j

attribute [instance] PolyU.inst

/-- the balanced case is a `PolyG` -/
def PolyU.toG {γ δ : ℝ} (A : PolyU γ δ) (hbal : ∑ j, A.p j = ∑ j, A.r j) : PolyG γ δ :=
  { N := A.N, inst := A.inst, P := A.P, ccw := A.ccw, p := A.p, r := A.r, ang := A.ang, pne := A.pne, bal := hbal }

noncomputable def pext (n : ℕ) (p : Fin n → ℕ) (j : ℕ) : ℕ := if j < n then lnat p j else if j = n then 0 else 1

noncomputable def rext (n k : ℕ) (r : Fin n → ℕ) (j : ℕ) : ℕ :=
  if j < n then lnat r j else if j = n then 1 else if j ≤ n + k then 2 else 0

theorem sum_pext (n k : ℕ) (p : Fin n → ℕ) :
    ∑ j : Fin (n + k + 2), pext n p j.val = ∑ j : Fin n, p j + (k + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => pext n p j) (n + k + 2)]
  refine (Finset.sum_range_add (fun j => pext n p j) n (k + 2)).trans ?_
  have h1 : ∑ x ∈ Finset.range n, pext n p x = ∑ j : Fin n, p j := by
    rw [← sum_lnat p]
    exact Finset.sum_congr rfl (fun x hx => by unfold pext; rw [if_pos (Finset.mem_range.mp hx)])
  have h2 : ∑ x ∈ Finset.range (k + 2), pext n p (n + x) = k + 1 := by
    rw [Finset.sum_range_succ' (fun x => pext n p (n + x)) (k + 1)]
    have h0 : pext n p (n + 0) = 0 := by unfold pext; rw [if_neg (by omega), if_pos (by omega)]
    have h3 : ∑ x ∈ Finset.range (k + 1), pext n p (n + (x + 1)) = ∑ x ∈ Finset.range (k + 1), 1 :=
      Finset.sum_congr rfl (fun x _ => by unfold pext; rw [if_neg (by omega), if_neg (by omega)])
    rw [h0, h3]; simp
  rw [h1, h2]

theorem sum_rext (n k : ℕ) (r : Fin n → ℕ) :
    ∑ j : Fin (n + k + 2), rext n k r j.val = ∑ j : Fin n, r j + (2 * k + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => rext n k r j) (n + k + 2)]
  refine (Finset.sum_range_add (fun j => rext n k r j) n (k + 2)).trans ?_
  have h1 : ∑ x ∈ Finset.range n, rext n k r x = ∑ j : Fin n, r j := by
    rw [← sum_lnat r]
    exact Finset.sum_congr rfl (fun x hx => by unfold rext; rw [if_pos (Finset.mem_range.mp hx)])
  have h2 : ∑ x ∈ Finset.range (k + 2), rext n k r (n + x) = 2 * k + 1 := by
    rw [Finset.sum_range_succ (fun x => rext n k r (n + x)) (k + 1), Finset.sum_range_succ' (fun x => rext n k r (n + x)) k]
    have h0 : rext n k r (n + 0) = 1 := by unfold rext; rw [if_neg (by omega), if_pos (by omega)]
    have hl : rext n k r (n + (k + 1)) = 0 := by unfold rext; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have h3 : ∑ x ∈ Finset.range k, rext n k r (n + (x + 1)) = ∑ x ∈ Finset.range k, 2 :=
      Finset.sum_congr rfl (fun x hx => by
        have := Finset.mem_range.mp hx
        unfold rext; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)])
    rw [hl, h0, h3]; simp; ring
  rw [h1, h2]

theorem pext_ne_rext (n k : ℕ) (p r : Fin n → ℕ) (hne : ∀ j, p j ≠ r j) {j : ℕ} (hj : j < n + k + 2) :
    pext n p j ≠ rext n k r j := by
  unfold pext rext
  by_cases h1 : j < n
  · rw [if_pos h1, if_pos h1, lnat_lt p h1, lnat_lt r h1]; exact hne ⟨j, h1⟩
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : j = n
    · rw [if_pos h2, if_pos h2]; omega
    · rw [if_neg h2, if_neg h2]
      by_cases h3 : j ≤ n + k
      · rw [if_pos h3]; omega
      · rw [if_neg h3]; omega

end Erdos634.Draft.Wk62
