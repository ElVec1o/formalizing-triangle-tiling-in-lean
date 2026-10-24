import Mathlib
import Erdos634.Draft.L1990NC2C

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 1 -- non-convex part NC2-D: `PolygonStripAffine`

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Lemma 3 / Theorem 1), Beeson-Zhang.

`polygon_strip_affine`: let `Z` be bounded with `frontier Z` contained in a finite union of segments `[P i, Q i]` that pairwise
meet only in endpoints (of the first segment), and let `(a, b)` be a strip containing no endpoint abscissa.  Then the vertical
section length of `Z` is affine on `(a, b)`.
-/

namespace Erdos634.Laczkovich.L1990NC2

open MeasureTheory Set Erdos634.Geometry Erdos634.CertCoord Erdos634.Laczkovich.L1990F3

/-- slope and intercept of the line through `P` and `Q` (junk if `P`, `Q` have equal abscissas). -/
noncomputable def sB (P Q : Plane) : ℝ := (Q 1 - P 1) / (Q 0 - P 0)
noncomputable def sA (P Q : Plane) : ℝ := P 1 - sB P Q * P 0

theorem seg_coords {P Q z : Plane} (h : z ∈ segment ℝ P Q) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z 0 = P 0 + t * (Q 0 - P 0) ∧ z 1 = P 1 + t * (Q 1 - P 1) := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := h
  refine ⟨t, ht, by linarith, ?_, ?_⟩ <;> simp <;> (obtain rfl : s = 1 - t := by linarith) <;> ring

theorem seg_graph_fwd {P Q : Plane} (hd : Q 0 ≠ P 0) {x y : ℝ} (h : mkPt x y ∈ segment ℝ P Q) :
    y = sA P Q + sB P Q * x := by
  obtain ⟨t, _, _, h0, h1⟩ := seg_coords h
  simp only [mkPt_zero, mkPt_one] at h0 h1
  have hd' : Q 0 - P 0 ≠ 0 := sub_ne_zero.2 hd
  have ht : t = (x - P 0) / (Q 0 - P 0) := by field_simp; linarith
  unfold sA sB
  rw [h1, ht]
  field_simp
  ring

theorem seg_graph_bwd {P Q : Plane} {a b : ℝ} (hspan : (P 0 ≤ a ∧ b ≤ Q 0) ∨ (Q 0 ≤ a ∧ b ≤ P 0)) {x : ℝ}
    (hx : x ∈ Ioo a b) : mkPt x (sA P Q + sB P Q * x) ∈ segment ℝ P Q := by
  have hdne : Q 0 - P 0 ≠ 0 := by
    rcases hspan with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [skip; skip] <;> intro h <;> linarith [hx.1, hx.2]
  set t : ℝ := (x - P 0) / (Q 0 - P 0) with ht
  have ht0 : 0 ≤ t ∧ t ≤ 1 := by
    rcases hspan with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hpos : 0 < Q 0 - P 0 := by linarith [hx.1, hx.2]
      constructor
      · exact div_nonneg (by linarith [hx.1]) hpos.le
      · rw [ht, div_le_one hpos]; linarith [hx.2]
    · have hneg : Q 0 - P 0 < 0 := by linarith [hx.1, hx.2]
      constructor
      · exact div_nonneg_of_nonpos (by linarith [hx.2]) hneg.le
      · rw [ht, div_le_one_of_neg hneg]; linarith [hx.1]
  refine ⟨1 - t, t, by linarith [ht0.2], ht0.1, by ring, ?_⟩
  ext i; fin_cases i
  · simp [ht]; field_simp; ring
  · simp [ht, sA, sB]; field_simp; ring

/-- **PolygonStripAffine.** -/
theorem polygon_strip_affine {ι : Type*} [Fintype ι] (Z : Set Plane) (R : ℝ) (hbd : ∀ p ∈ Z, |p 1| ≤ R)
    (P Q : ι → Plane) (a b : ℝ) (hab : a < b)
    (hfront : frontier Z ⊆ ⋃ i, segment ℝ (P i) (Q i))
    (hend : ∀ i, (P i 0 ≤ a ∨ b ≤ P i 0) ∧ (Q i 0 ≤ a ∨ b ≤ Q i 0))
    (hmeet : ∀ i j z, i ≠ j → z ∈ segment ℝ (P i) (Q i) → z ∈ segment ℝ (P j) (Q j) → z = P i ∨ z = Q i) :
    ∃ A B : ℝ, ∀ x ∈ Ioo a b, Lsec Z x = A + B * x := by
  classical
  set J : Finset ι := Finset.univ.filter (fun i => ∃ z ∈ segment ℝ (P i) (Q i), a < z 0 ∧ z 0 < b) with hJ
  have hspan : ∀ i ∈ J, (P i 0 ≤ a ∧ b ≤ Q i 0) ∨ (Q i 0 ≤ a ∧ b ≤ P i 0) := by
    intro i hi
    obtain ⟨z, hz, hz1, hz2⟩ := (Finset.mem_filter.1 hi).2
    obtain ⟨t, ht0, ht1, h0, _⟩ := seg_coords hz
    obtain ⟨hp, hq⟩ := hend i
    rcases hp with hp | hp <;> rcases hq with hq | hq
    · exfalso; nlinarith
    · left; exact ⟨hp, hq⟩
    · right; exact ⟨hq, hp⟩
    · exfalso; nlinarith
  have hdne : ∀ i ∈ J, Q i 0 ≠ P i 0 := by
    intro i hi h
    rcases hspan i hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  have hin : ∀ i ∈ J, ∀ x y, x ∈ Ioo a b → (mkPt x y ∈ segment ℝ (P i) (Q i) ↔ y = sA (P i) (Q i) + sB (P i) (Q i) * x) := by
    intro i hi x y hx
    constructor
    · exact seg_graph_fwd (hdne i hi)
    · rintro rfl; exact seg_graph_bwd (hspan i hi) hx
  have hne : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ x ∈ Ioo a b,
      sA (P i) (Q i) + sB (P i) (Q i) * x ≠ sA (P j) (Q j) + sB (P j) (Q j) * x := by
    intro i hi j hj hij x hx heq
    have h1 := (hin i hi x _ hx).2 rfl
    have h2 := (hin j hj x _ hx).2 heq
    rcases hmeet i j _ hij h1 h2 with h | h
    · have := hend i; rw [← h] at this; simp only [mkPt_zero] at this
      rcases this.1 with h' | h' <;> linarith [hx.1, hx.2]
    · have := hend i; rw [← h] at this; simp only [mkPt_zero] at this
      rcases this.2 with h' | h' <;> linarith [hx.1, hx.2]
  obtain ⟨n, α', β', hord, hcov⟩ := sort_affine J (fun i => sA (P i) (Q i)) (fun i => sB (P i) (Q i)) a b hab hne
  refine lsec_affine_of_graphs Z (ordConnected_Ioo) n α' β' R hbd ?_ hord
  intro x hx y hy
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hfront hy)
  have hiJ : i ∈ J := Finset.mem_filter.2 ⟨Finset.mem_univ _, mkPt x y, hi, by simpa using hx.1, by simpa using hx.2⟩
  have hy' := (hin i hiJ x y hx).1 hi
  obtain ⟨m, hm, h1, h2⟩ := hcov i hiJ
  exact ⟨m, hm, by rw [h1, h2]; exact hy'⟩

end Erdos634.Laczkovich.L1990NC2

#print axioms Erdos634.Laczkovich.L1990NC2.polygon_strip_affine
