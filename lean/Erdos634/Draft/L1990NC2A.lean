import Mathlib
import Erdos634.Draft.L1990NCC

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 1 -- non-convex part NC2-A: the abstract strip lemma

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), proof of Lemma 3 / Theorem 1), Beeson-Zhang.

Let `Z` be a bounded set of the plane, `I` an interval, and `n` affine functions `g_m x = alpha_m + beta_m x` that are strictly
ordered on `I` and contain the frontier slices of `Z` over `I`.  Then the vertical section length of `Z` is affine on `I`:
each gap between consecutive graphs lies wholly in `Z` or wholly outside (the cell between two graphs over an interval is convex,
hence preconnected, and misses the frontier), the outer rays lie outside by boundedness, and the section is the union of the
`Z`-gaps up to a finite set.
-/

namespace Erdos634.Laczkovich.L1990NC2

open MeasureTheory Set Erdos634.Geometry Erdos634.CertCoord Erdos634.Laczkovich.L1990F3

theorem mkPt_eta (p : Plane) : mkPt (p 0) (p 1) = p := by
  ext i; fin_cases i <;> simp

/-- The open cell between two affine graphs over `I`. -/
def cell (a b : ℝ → ℝ) (I : Set ℝ) : Set Plane := {p | p 0 ∈ I ∧ a (p 0) < p 1 ∧ p 1 < b (p 0)}

theorem pre_dich {s t : Set Plane} (hs : IsPreconnected s) {p q : Plane} (hp : p ∈ s) (hpt : p ∈ t)
    (hq : q ∈ s) (hqt : q ∉ t) : (s ∩ frontier t).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hpi : p ∈ interior t := by
    by_contra h
    have : p ∈ frontier t := ⟨subset_closure hpt, h⟩
    have h2 : p ∈ s ∩ frontier t := ⟨hp, this⟩
    rw [hne] at h2; exact h2
  have hqc : q ∈ (closure t)ᶜ := by
    intro h
    have hqi : q ∉ interior t := fun hi => hqt (interior_subset hi)
    have h2 : q ∈ s ∩ frontier t := ⟨hq, ⟨h, hqi⟩⟩
    rw [hne] at h2; exact h2
  have hcov : s ⊆ interior t ∪ (closure t)ᶜ := by
    intro x hx
    by_cases hxc : x ∈ closure t
    · left
      by_contra hxi
      have h2 : x ∈ s ∩ frontier t := ⟨hx, ⟨hxc, hxi⟩⟩
      rw [hne] at h2; exact h2
    · right; exact hxc
  obtain ⟨r, _, hr1, hr2⟩ := hs (interior t) (closure t)ᶜ isOpen_interior isClosed_closure.isOpen_compl hcov
    ⟨p, hp, hpi⟩ ⟨q, hq, hqc⟩
  exact hr2 (subset_closure (interior_subset hr1))

theorem convex_cell {I : Set ℝ} (hI : I.OrdConnected) (a₀ a₁ b₀ b₁ : ℝ) :
    Convex ℝ (cell (fun x => a₀ + a₁ * x) (fun x => b₀ + b₁ * x) I) := by
  rw [convex_iff_forall_pos]
  intro p hp q hq s t hs ht hst
  obtain ⟨hp0, hp1, hp2⟩ := hp
  obtain ⟨hq0, hq1, hq2⟩ := hq
  have e0 : (s • p + t • q) 0 = s * p 0 + t * q 0 := by simp
  have e1 : (s • p + t • q) 1 = s * p 1 + t * q 1 := by simp
  obtain rfl : s = 1 - t := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [e0]
    rcases le_total (p 0) (q 0) with h | h
    · refine hI.out hp0 hq0 ⟨?_, ?_⟩ <;> nlinarith [mul_nonneg ht.le (sub_nonneg.2 h), mul_nonneg hs.le (sub_nonneg.2 h)]
    · refine hI.out hq0 hp0 ⟨?_, ?_⟩ <;> nlinarith [mul_nonneg ht.le (sub_nonneg.2 h), mul_nonneg hs.le (sub_nonneg.2 h)]
  · simp only [e0, e1]
    nlinarith [mul_pos hs (sub_pos.2 hp1), mul_pos ht (sub_pos.2 hq1)]
  · simp only [e0, e1]
    nlinarith [mul_pos hs (sub_pos.2 hp2), mul_pos ht (sub_pos.2 hq2)]

/-- Dichotomy: a convex cell missing the frontier of `Z` lies in `Z` or misses `Z`. -/
theorem cell_dich (Z : Set Plane) {I : Set ℝ} (hI : I.OrdConnected) (a₀ a₁ b₀ b₁ : ℝ)
    (hfr : ∀ p ∈ cell (fun x => a₀ + a₁ * x) (fun x => b₀ + b₁ * x) I, p ∉ frontier Z) :
    cell (fun x => a₀ + a₁ * x) (fun x => b₀ + b₁ * x) I ⊆ Z ∨
      ∀ p ∈ cell (fun x => a₀ + a₁ * x) (fun x => b₀ + b₁ * x) I, p ∉ Z := by
  by_contra hc
  rw [not_or] at hc
  obtain ⟨h1, h2⟩ := hc
  obtain ⟨q, hq, hqZ⟩ := Set.not_subset.1 h1
  push_neg at h2
  obtain ⟨p, hp, hpZ⟩ := h2
  have hpre := (convex_cell hI a₀ a₁ b₀ b₁).isPreconnected
  obtain ⟨r, hr, hrf⟩ := pre_dich hpre hp hpZ hq hqZ
  exact hfr r hr hrf

/-- A vertical ray avoiding the frontier of a set that is bounded in the ordinate lies outside the set. -/
theorem ray_up (Z : Set Plane) (R : ℝ) (hbd : ∀ p ∈ Z, |p 1| ≤ R) (x c : ℝ)
    (hfr : ∀ y, c < y → mkPt x y ∉ frontier Z) : ∀ y, c < y → mkPt x y ∉ Z := by
  by_contra hc
  push_neg at hc
  obtain ⟨y0, hy0, hy0Z⟩ := hc
  have hpre : IsPreconnected ((fun y => mkPt x y) '' Ioi c) :=
    (isPreconnected_Ioi).image _ (continuous_mkPt_right x).continuousOn
  have hout : ∃ q ∈ (fun y => mkPt x y) '' Ioi c, q ∉ Z := by
    refine ⟨mkPt x (max (c + 1) (R + 1)), ⟨_, lt_of_lt_of_le (show c < c + 1 by linarith) (le_max_left _ _), rfl⟩, fun hq => ?_⟩
    have := hbd _ hq
    simp only [mkPt_one] at this
    have h2 := le_max_right (c + 1) (R + 1)
    have h3 := le_abs_self (max (c + 1) (R + 1))
    linarith
  obtain ⟨q, hqs, hqZ⟩ := hout
  obtain ⟨r, ⟨y1, hy1, rfl⟩, hrf⟩ := pre_dich hpre ⟨y0, hy0, rfl⟩ hy0Z hqs hqZ
  exact hfr y1 hy1 hrf

theorem ray_down (Z : Set Plane) (R : ℝ) (hbd : ∀ p ∈ Z, |p 1| ≤ R) (x c : ℝ)
    (hfr : ∀ y, y < c → mkPt x y ∉ frontier Z) : ∀ y, y < c → mkPt x y ∉ Z := by
  by_contra hc
  push_neg at hc
  obtain ⟨y0, hy0, hy0Z⟩ := hc
  have hpre : IsPreconnected ((fun y => mkPt x y) '' Iio c) :=
    (isPreconnected_Iio).image _ (continuous_mkPt_right x).continuousOn
  have hout : ∃ q ∈ (fun y => mkPt x y) '' Iio c, q ∉ Z := by
    refine ⟨mkPt x (min (c - 1) (-R - 1)), ⟨_, lt_of_le_of_lt (min_le_left _ _) (show c - 1 < c by linarith), rfl⟩, fun hq => ?_⟩
    have := hbd _ hq
    simp only [mkPt_one] at this
    have h2 := min_le_right (c - 1) (-R - 1)
    have h3 := neg_abs_le (min (c - 1) (-R - 1))
    linarith
  obtain ⟨q, hqs, hqZ⟩ := hout
  obtain ⟨r, ⟨y1, hy1, rfl⟩, hrf⟩ := pre_dich hpre ⟨y0, hy0, rfl⟩ hy0Z hqs hqZ
  exact hfr y1 hy1 hrf

end Erdos634.Laczkovich.L1990NC2
