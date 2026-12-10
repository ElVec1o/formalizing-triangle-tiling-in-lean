import Mathlib
import Erdos634.Draft.Wk27L12Final

/-!
# Wk29L12Inj: for polygons with at least 4 vertices the injectivity hypotheses of Laczkovich 1990 Lemma 12 are automatic (2026-11-22)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Combinatorica 10 (1990), Lemma 12), Beeson-Zhang.

`Wk27L12Final.laczkovich1990_lemma12` assumes `Function.Injective P.v` and `Function.Injective Q.v` ("the vertices are distinct").  For `n >= 4` this follows from the `SimpleLoop` axioms (`nonadj`, `adj`):
* `simpleLoop_ne_succ`: `P.v i != P.v (i+1)` (else the edges `i-1` and `i+1`, which are non-adjacent for `n >= 4`, would share the point);
* `simpleLoop_injective`: all vertices pairwise distinct (non-adjacent edges are disjoint, adjacent vertices differ).
* `lemma12_noinj`: Lemma 12 for `SimpleLoop (m+4)` polygons `P`, `Q` WITHOUT the two injectivity hypotheses.
NAMED (exact): for `n = 3` the axioms do not give injectivity (a `SimpleLoop 3` with all three vertices equal satisfies `nonadj` vacuously and `adj`); for `P` it follows from `0 < shoe P.v`, for `Q` the triangle
case (an image triangle collapsing to a point) is not treated.  The hypothesis `V_i in U` is NOT removed: it is false in general for straight vertices (a vertex of `P` on the interior of a triangle side), and for
non-straight corners the local-geometry derivation is not written.
-/

namespace Erdos634.Draft.Wk29L12Inj

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.CertCoord
open Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E
open Erdos634.Draft.Wk25Shoe (shoe)
open Erdos634.Draft.Wk27L12Final

theorem fin_two_ne {k : ℕ} (i : Fin (k + 4)) : i + 1 ≠ i - 1 := by
  intro h
  have h1 : (1 : Fin (k+4)).val = 1 := rfl
  rw [sub_eq_add_neg] at h
  have h' : (1 : Fin (k+4)) = -1 := add_left_cancel h
  have h2 : (1 : Fin (k+4)) + 1 = 0 := by
    nth_rewrite 2 [h']; exact add_neg_cancel _
  have := congrArg Fin.val h2
  rw [Fin.val_add, h1, Nat.mod_eq_of_lt (by omega)] at this
  simp at this

theorem fin_three_ne {k : ℕ} (i : Fin (k + 4)) : i + 1 + 1 ≠ i - 1 := by
  intro h
  have h1 : (1 : Fin (k+4)).val = 1 := rfl
  rw [sub_eq_add_neg, add_assoc] at h
  have h' : (1 : Fin (k+4)) + 1 = -1 := add_left_cancel h
  have h2 : (1 : Fin (k+4)) + 1 + 1 = 0 := by
    rw [h']; exact neg_add_cancel _
  have := congrArg Fin.val h2
  rw [Fin.val_add, Fin.val_add, h1, Nat.mod_eq_of_lt (by omega : 1 + 1 < k + 4), Nat.mod_eq_of_lt (by omega : 1 + 1 + 1 < k + 4)] at this
  simp at this

theorem simpleLoop_ne_succ {k : ℕ} (P : SimpleLoop (k + 4)) (i : Fin (k + 4)) : P.v i ≠ P.v (i + 1) := by
  intro h
  have hd := P.nonadj (i - 1) (i + 1) (fun e => fin_two_ne i (by rw [e])) (by rw [sub_add_cancel]; intro e; simpa using e)
    (fun e => fin_three_ne i e)
  have e1 : P.v i ∈ segment ℝ (P.v (i - 1)) (P.v (i - 1 + 1)) := by
    rw [sub_add_cancel]; exact right_mem_segment ℝ _ _
  have e2 : P.v i ∈ segment ℝ (P.v (i + 1)) (P.v (i + 1 + 1)) := by
    rw [h]; exact left_mem_segment ℝ _ _
  exact Set.disjoint_left.1 hd e1 e2

theorem simpleLoop_injective {k : ℕ} (P : SimpleLoop (k + 4)) : Function.Injective P.v := by
  intro i j h
  by_contra hne
  by_cases h1 : j = i + 1
  · rw [h1] at h; exact simpleLoop_ne_succ P i h
  by_cases h2 : i = j + 1
  · rw [h2] at h; exact simpleLoop_ne_succ P j h.symm
  have hd := P.nonadj i j (fun e => hne e.symm) h1 (fun e => h2 e.symm)
  exact Set.disjoint_left.1 hd (left_mem_segment ℝ _ _) (by rw [h]; exact left_mem_segment ℝ _ _)

/-- **Lemma 12 (Laczkovich 1990), polygons with at least four vertices, without the injectivity hypotheses.** -/
theorem lemma12_noinj {m N : ℕ} (P : SimpleLoop (m + 4)) (hccw : 0 < shoe P.v)
    (a b c : Fin N → Plane) (hpos : ∀ j, 0 < oriP (a j) (b j) (c j))
    (hcover : (⋃ j, closedTri (a j) (b j) (c j)) = loopRegion P)
    (hdisj : ∀ j k, j ≠ k → Disjoint (interior (closedTri (a j) (b j) (c j))) (interior (closedTri (a k) (b k) (c k))))
    (U : Finset Plane) (haU : ∀ j, a j ∈ U) (hbU : ∀ j, b j ∈ U) (hcU : ∀ j, c j ∈ U) (hPU : ∀ i, P.v i ∈ U)
    (φ : Plane → Plane)
    (hcol : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, Collinear ℝ ({x, y, z} : Set Plane) → Collinear ℝ ({φ x, φ y, φ z} : Set Plane))
    (horient : ∀ j, 0 ≤ oriP (φ (a j)) (φ (b j)) (φ (c j)))
    (Q : SimpleLoop (m + 4)) (hQ : ∀ i, Q.v i = φ (P.v i)) :
    Erdos634.Draft.Wk25W01Aux.W01 Q.v ∧
    (∀ j k, 0 < oriP (φ (a j)) (φ (b j)) (φ (c j)) → 0 < oriP (φ (a k)) (φ (b k)) (φ (c k)) → j ≠ k →
      Disjoint (interior (closedTri (φ (a j)) (φ (b j)) (φ (c j)))) (interior (closedTri (φ (a k)) (φ (b k)) (φ (c k))))) ∧
    (⋃ j ∈ {j | 0 < oriP (φ (a j)) (φ (b j)) (φ (c j))}, closedTri (φ (a j)) (φ (b j)) (φ (c j))) = loopRegion Q :=
  laczkovich1990_lemma12 (m := m + 1) P (simpleLoop_injective P) hccw a b c hpos hcover hdisj U haU hbU hcU hPU φ hcol horient
    Q hQ (simpleLoop_injective Q)

end Erdos634.Draft.Wk29L12Inj

#print axioms Erdos634.Draft.Wk29L12Inj.simpleLoop_injective
#print axioms Erdos634.Draft.Wk29L12Inj.lemma12_noinj
