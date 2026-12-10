import Mathlib
import Erdos634.Draft.Wk41A

/-!
# Wk41B: the constant-loop branch of Lemma 12 (n = 3), (2026-11-26)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Combinatorica 10 (1990), Lemma 12), Beeson-Zhang.

When the image loop `Q = phi(P)` of a triangle collapses to a point (the one `SimpleLoop 3` that is not injective, see `Wk41A`), the conclusion of Lemma 12 still holds:
no image tile is positively oriented, so non-overlap is vacuous and the union is empty, which is `loopRegion Q` (winding number 0 off the point).
* `windP_const`: winding number of a constant loop is `0` off it.  `loopRegion_const`: its region is empty.
* `core_const`: the analytic half (`Wk27L12Core.lemma12_core`) for a constant `Q`, from the chain identity `hchain`.
-/

namespace Erdos634.Draft.Wk41B

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.CertCoord
open Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E
open Erdos634.Draft.Wk25W01Aux (W01)
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)
open Erdos634.Draft.Wk27L12Core
local notation "tC" => Erdos634.Draft.LaczFormal.WN.toC

theorem windP_const {n : ℕ} [NeZero n] (f : Fin n → Plane) (hc : ∀ i, f i = f 0) {z : Plane} (hz : z ∉ edgeSetP f) :
    windP f z = 0 := by
  unfold Erdos634.Draft.LaczFormal.WN.windP Erdos634.Draft.LaczFormal.WN.wind Erdos634.Draft.LaczFormal.WN.turnSum
    Erdos634.Draft.LaczFormal.WN.angStep
  have hne : ∀ i, tC (f i) - tC z ≠ 0 := by
    intro i h
    apply hz
    have : f i = z := Erdos634.Draft.LaczFormal.WN.toC.injective (sub_eq_zero.1 h)
    rw [← this]
    exact Set.mem_iUnion.2 ⟨i, left_mem_segment ℝ _ _⟩
  have : ∀ i : Fin n, Complex.arg ((tC (f (i + 1)) - tC z) / (tC (f i) - tC z)) = 0 := by
    intro i
    rw [hc (i + 1), hc i, div_self (by rw [← hc i]; exact hne i)]
    simp
  simp [this]

theorem loopRegion_const {n : ℕ} [NeZero n] (Q : SimpleLoop n) (hc : ∀ i, Q.v i = Q.v 0) : loopRegion Q = ∅ := by
  have : {z | z ∉ edgeSetP Q.v ∧ windP Q.v z ≠ 0} = (∅ : Set Plane) := by
    apply Set.eq_empty_of_forall_notMem
    rintro z ⟨h1, h2⟩
    exact h2 (windP_const Q.v hc h1)
  unfold loopRegion
  rw [this, closure_empty]

theorem core_const {m N : ℕ} (Q : SimpleLoop (m + 3)) (hc : ∀ i, Q.v i = Q.v 0)
    (A B C : Fin N → Plane) (hor : ∀ j, 0 ≤ oriP (A j) (B j) (C j))
    (T : Finset Plane) (hA : ∀ j, A j ∈ T) (hB : ∀ j, B j ∈ T) (hC : ∀ j, C j ∈ T) (hQ : ∀ i, Q.v i ∈ T)
    (hchain : ∀ z, GenP T z → ∑ j, twP (A j) (B j) (C j) z = windP Q.v z) :
    W01 Q.v ∧
    (∀ j k, 0 < oriP (A j) (B j) (C j) → 0 < oriP (A k) (B k) (C k) → j ≠ k →
      Disjoint (interior (closedTri (A j) (B j) (C j))) (interior (closedTri (A k) (B k) (C k)))) ∧
    (⋃ j ∈ {j | 0 < oriP (A j) (B j) (C j)}, closedTri (A j) (B j) (C j)) = loopRegion Q := by
  have hcase : ∀ z, GenP T z → ∀ j, (0 < oriP (A j) (B j) (C j) ∧ ((twP (A j) (B j) (C j) z = 1 ∧ z ∈ openTri (A j) (B j) (C j)) ∨
      (twP (A j) (B j) (C j) z = 0 ∧ z ∉ closedTri (A j) (B j) (C j)))) ∨ (oriP (A j) (B j) (C j) = 0 ∧ twP (A j) (B j) (C j) z = 0) := by
    intro z hz j
    exact twP_cases _ _ _ _ (hor j) (hz _ (hA j) _ (hB j)) (hz _ (hB j) _ (hC j)) (hz _ (hC j) _ (hA j))
  have tnn : ∀ z, GenP T z → ∀ j, 0 ≤ twP (A j) (B j) (C j) z := by
    intro z hz j
    rcases hcase z hz j with ⟨-, h | h⟩ | ⟨-, h⟩
    · rw [h.1]; norm_num
    · rw [h.1]
    · rw [h]
  have hzero : ∀ z, GenP T z → ∀ j, twP (A j) (B j) (C j) z = 0 := by
    intro z hz j
    have hs : ∑ j, twP (A j) (B j) (C j) z = 0 := by
      rw [hchain z hz]
      exact windP_const Q.v hc (gen_not_edge Q T hQ hz)
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => tnn z hz i)).1 hs j (Finset.mem_univ _)
  have hnone : ∀ j, ¬ 0 < oriP (A j) (B j) (C j) := by
    intro j hj
    obtain ⟨z0, hz0, -⟩ := openTri_near (A j) (B j) (C j) hj 1 one_pos
    have hopen : IsOpen (openTri (A j) (B j) (C j)) := by
      rw [← interior_closedTri _ _ _ hj]; exact isOpen_interior
    obtain ⟨z, hzo, hzG⟩ := exists_generic T hopen ⟨z0, hz0⟩
    have h0 := hzero z hzG j
    rcases hcase z hzG j with ⟨-, ⟨h, -⟩ | ⟨-, h⟩⟩ | ⟨h, -⟩
    · rw [h0] at h; norm_num at h
    · exact h (interior_subset (by rw [interior_closedTri _ _ _ hj]; exact hzo))
    · exact hj.ne' h
  have hW : W01 Q.v := fun z hz => Or.inl (windP_const Q.v hc hz)
  refine ⟨hW, fun j k hj _ _ => absurd hj (hnone j), ?_⟩
  rw [loopRegion_const Q hc]
  apply Set.eq_empty_of_forall_notMem
  intro y hy
  obtain ⟨j, hj, -⟩ := Set.mem_iUnion₂.1 hy
  exact hnone j hj

end Erdos634.Draft.Wk41B

#print axioms Erdos634.Draft.Wk41B.windP_const
#print axioms Erdos634.Draft.Wk41B.loopRegion_const
#print axioms Erdos634.Draft.Wk41B.core_const
