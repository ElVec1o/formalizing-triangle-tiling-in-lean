import Mathlib
import Erdos634.Draft.Wk41B

/-!
# Wk41C: Laczkovich 1990 Lemma 12 for every `SimpleLoop (m+3)`, NO injectivity hypothesis (n = 3 residual closed) (2026-11-26)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Combinatorica 10 (1990), Lemma 12 and its proof), Beeson-Zhang (corpus machinery).

`Wk27L12Final.laczkovich1990_lemma12` takes `hinjP : Injective P.v` and `hinjQ : Injective Q.v`; `Wk29L12Inj.lemma12_noinj` removes them for `n >= 4`.  Here, for ALL `n = m+3` (so including `n = 3`):
* `chain_form`: the chain half of the printed proof (`sum_j twP (phi a_j, phi b_j, phi c_j) z = windP Q z` at generic `z`), needs only `P` injective, not `Q`.
* `lemma12_all` (reading (b), polygon = `SimpleLoop` of the corpus): `P` injective is DERIVED from `0 < shoe P.v` (`Wk41A.inj_of_shoe_pos`); `Q` is injective or constant (`Wk41A.loop_inj_or_const`);
  injective: `laczkovich1990_lemma12`; constant: `Wk41B.core_const`.  Conclusion identical to the print's.  There is NO counterexample: the hypothesis that D4 feared is not needed.
* `lemma12_reading_a`: reading (a) (polygon = injective vertex map): the printed hypothesis `hinjQ` is kept (it is then part of the print's meaning of "polygon"), `hinjP` is derived.
-/

namespace Erdos634.Draft.Wk41C

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.CertCoord
open Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E
open Erdos634.Draft.Wk25W01Aux (W01)
open Erdos634.Draft.Wk25Shoe (shoe)
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)
open Erdos634.Draft.Wk27L12Core Erdos634.Draft.Wk27L12Chain Erdos634.Draft.Wk27L12Final

theorem chain_form {m N : ℕ} (P : SimpleLoop (m + 3)) (hinjP : Function.Injective P.v) (hccw : 0 < shoe P.v)
    (a b c : Fin N → Plane) (hpos : ∀ j, 0 < oriP (a j) (b j) (c j))
    (hcover : (⋃ j, closedTri (a j) (b j) (c j)) = loopRegion P)
    (hdisj : ∀ j k, j ≠ k → Disjoint (interior (closedTri (a j) (b j) (c j))) (interior (closedTri (a k) (b k) (c k))))
    (U : Finset Plane) (haU : ∀ j, a j ∈ U) (hbU : ∀ j, b j ∈ U) (hcU : ∀ j, c j ∈ U) (hPU : ∀ i, P.v i ∈ U)
    (φ : Plane → Plane)
    (hcol : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, Collinear ℝ ({x, y, z} : Set Plane) → Collinear ℝ ({φ x, φ y, φ z} : Set Plane))
    (Q : SimpleLoop (m + 3)) (hQ : ∀ i, Q.v i = φ (P.v i)) :
    ∀ z, GenP (U.image φ) z → ∑ j, twP (φ (a j)) (φ (b j)) (φ (c j)) z = windP Q.v z := by
  have hth := horig_th P hinjP hccw a b c hpos hcover hdisj U haU hbU hcU hPU
  intro z hz
  have hci := chain_identity P.v a b c U haU hbU hcU hPU hth (fun x y => th z (φ x) (φ y)) (cochain_image U φ hcol hz)
  beta_reduce at hci
  have e1 : ∑ i, th z (φ (P.v i)) (φ (P.v (i + 1))) = 2 * Real.pi * windP Q.v z := by
    rw [two_pi_windP]
    apply Finset.sum_congr rfl
    intro i _
    rw [hQ, hQ]
  have e2 : ∑ j, (th z (φ (a j)) (φ (b j)) + th z (φ (b j)) (φ (c j)) + th z (φ (c j)) (φ (a j)))
      = 2 * Real.pi * ∑ j, twP (φ (a j)) (φ (b j)) (φ (c j)) z := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => th_tri _ _ _ _)
  rw [e1, e2] at hci
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  exact mul_left_cancel₀ hpi hci

/-- **Lemma 12 (Laczkovich 1990), every polygon `SimpleLoop (m+3)` (including triangles), no injectivity hypothesis.** -/
theorem lemma12_all {m N : ℕ} (P : SimpleLoop (m + 3)) (hccw : 0 < shoe P.v)
    (a b c : Fin N → Plane) (hpos : ∀ j, 0 < oriP (a j) (b j) (c j))
    (hcover : (⋃ j, closedTri (a j) (b j) (c j)) = loopRegion P)
    (hdisj : ∀ j k, j ≠ k → Disjoint (interior (closedTri (a j) (b j) (c j))) (interior (closedTri (a k) (b k) (c k))))
    (U : Finset Plane) (haU : ∀ j, a j ∈ U) (hbU : ∀ j, b j ∈ U) (hcU : ∀ j, c j ∈ U) (hPU : ∀ i, P.v i ∈ U)
    (φ : Plane → Plane)
    (hcol : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, Collinear ℝ ({x, y, z} : Set Plane) → Collinear ℝ ({φ x, φ y, φ z} : Set Plane))
    (horient : ∀ j, 0 ≤ oriP (φ (a j)) (φ (b j)) (φ (c j)))
    (Q : SimpleLoop (m + 3)) (hQ : ∀ i, Q.v i = φ (P.v i)) :
    W01 Q.v ∧
    (∀ j k, 0 < oriP (φ (a j)) (φ (b j)) (φ (c j)) → 0 < oriP (φ (a k)) (φ (b k)) (φ (c k)) → j ≠ k →
      Disjoint (interior (closedTri (φ (a j)) (φ (b j)) (φ (c j)))) (interior (closedTri (φ (a k)) (φ (b k)) (φ (c k))))) ∧
    (⋃ j ∈ {j | 0 < oriP (φ (a j)) (φ (b j)) (φ (c j))}, closedTri (φ (a j)) (φ (b j)) (φ (c j))) = loopRegion Q := by
  have hinjP := Erdos634.Draft.Wk41A.inj_of_shoe_pos P hccw
  rcases Erdos634.Draft.Wk41A.loop_inj_or_const Q with hinjQ | hcQ
  · exact laczkovich1990_lemma12 P hinjP hccw a b c hpos hcover hdisj U haU hbU hcU hPU φ hcol horient Q hQ hinjQ
  · exact Erdos634.Draft.Wk41B.core_const Q hcQ (fun j => φ (a j)) (fun j => φ (b j)) (fun j => φ (c j)) horient (U.image φ)
      (fun j => Finset.mem_image_of_mem φ (haU j)) (fun j => Finset.mem_image_of_mem φ (hbU j))
      (fun j => Finset.mem_image_of_mem φ (hcU j))
      (fun i => by rw [hQ]; exact Finset.mem_image_of_mem φ (hPU i))
      (chain_form P hinjP hccw a b c hpos hcover hdisj U haU hbU hcU hPU φ hcol Q hQ)

/-- Reading (a): "polygon" = injective vertex map for `Q` (the print's own meaning); `P` injective is derived. -/
theorem lemma12_reading_a {m N : ℕ} (P : SimpleLoop (m + 3)) (hccw : 0 < shoe P.v)
    (a b c : Fin N → Plane) (hpos : ∀ j, 0 < oriP (a j) (b j) (c j))
    (hcover : (⋃ j, closedTri (a j) (b j) (c j)) = loopRegion P)
    (hdisj : ∀ j k, j ≠ k → Disjoint (interior (closedTri (a j) (b j) (c j))) (interior (closedTri (a k) (b k) (c k))))
    (U : Finset Plane) (haU : ∀ j, a j ∈ U) (hbU : ∀ j, b j ∈ U) (hcU : ∀ j, c j ∈ U) (hPU : ∀ i, P.v i ∈ U)
    (φ : Plane → Plane)
    (hcol : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, Collinear ℝ ({x, y, z} : Set Plane) → Collinear ℝ ({φ x, φ y, φ z} : Set Plane))
    (horient : ∀ j, 0 ≤ oriP (φ (a j)) (φ (b j)) (φ (c j)))
    (Q : SimpleLoop (m + 3)) (hQ : ∀ i, Q.v i = φ (P.v i)) (hinjQ : Function.Injective Q.v) :
    W01 Q.v ∧
    (∀ j k, 0 < oriP (φ (a j)) (φ (b j)) (φ (c j)) → 0 < oriP (φ (a k)) (φ (b k)) (φ (c k)) → j ≠ k →
      Disjoint (interior (closedTri (φ (a j)) (φ (b j)) (φ (c j)))) (interior (closedTri (φ (a k)) (φ (b k)) (φ (c k))))) ∧
    (⋃ j ∈ {j | 0 < oriP (φ (a j)) (φ (b j)) (φ (c j))}, closedTri (φ (a j)) (φ (b j)) (φ (c j))) = loopRegion Q :=
  laczkovich1990_lemma12 P (Erdos634.Draft.Wk41A.inj_of_shoe_pos P hccw) hccw a b c hpos hcover hdisj U haU hbU hcU hPU φ hcol horient Q hQ hinjQ

end Erdos634.Draft.Wk41C

#print axioms Erdos634.Draft.Wk41C.chain_form
#print axioms Erdos634.Draft.Wk41C.lemma12_all
#print axioms Erdos634.Draft.Wk41C.lemma12_reading_a
