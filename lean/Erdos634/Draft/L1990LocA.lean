import Mathlib
import Erdos634.Draft.LaczFormal1990F4b

/-!
# Laczkovich, Combinatorica 10 (1990), Lemma 3 for non-convex P -- leaf LocA: no vertical frontier segment through a convex vertex

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Lemma 3), Beeson-Zhang.

Step 1 of `internal working notes`.
`no_vertical_segment`: let `Z` be closed, `V` a point at which `Z` is locally convex (`Convex (Z ∩ ball V ε)`) and such that every open
vertical segment through `V` meets `interior Z` (the printed clause "every open vertical segment containing V intersects the interior").
Then no nondegenerate vertical segment starting at `V` lies in `frontier Z`.
-/

namespace Erdos634.Laczkovich.L1990Loc

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Laczkovich.L1990F4b

theorem dist_mkPt_le (a b c d : ℝ) : dist (mkPt a b) (mkPt c d) ≤ |a - c| + |b - d| := by
  have h := dist_sq_mkPt a b c d
  have h2 : dist (mkPt a b) (mkPt c d) ^ 2 ≤ (|a - c| + |b - d|) ^ 2 := by
    rw [h]
    nlinarith [sq_abs (a - c), sq_abs (b - d), abs_nonneg (a - c), abs_nonneg (b - d), mul_nonneg (abs_nonneg (a - c)) (abs_nonneg (b - d))]
  have := abs_le_of_sq_le_sq h2 (by positivity)
  exact (le_abs_self _).trans this

theorem mem_segment_vert {V V' : Plane} (h0 : V' 0 = V 0) {τ : ℝ} (h1 : 0 ≤ τ) (h2 : τ ≤ 1) :
    mkPt (V 0) (V 1 + τ * (V' 1 - V 1)) ∈ segment ℝ V V' := by
  refine ⟨1 - τ, τ, by linarith, h1, by ring, ?_⟩
  ext i; fin_cases i
  · simp [h0]; ring
  · simp; ring

theorem no_vertical_segment {Z : Set Plane} (hZ : IsClosed Z) {V V' : Plane} (h0 : V' 0 = V 0) (hne : V' 1 ≠ V 1)
    (hseg : segment ℝ V V' ⊆ frontier Z) {ε : ℝ} (hε : 0 < ε) (hconv : Convex ℝ (Z ∩ Metric.ball V ε))
    (hVS : ∀ y1 y2 : ℝ, y1 < V 1 → V 1 < y2 → ∃ t, y1 < t ∧ t < y2 ∧ mkPt (V 0) t ∈ interior Z) : False := by
  set d : ℝ := V' 1 - V 1 with hd
  have hd0 : d ≠ 0 := sub_ne_zero.2 hne
  have hdabs : 0 < |d| := abs_pos.2 hd0
  set s : ℝ := min (ε / 2) |d| with hs
  have hs0 : 0 < s := lt_min (by linarith) hdabs
  obtain ⟨w, hw1, hw2, hW⟩ := hVS (V 1 - s) (V 1 + s) (by linarith) (by linarith)
  have hwabs : |w - V 1| < s := abs_lt.2 ⟨by linarith, by linarith⟩
  have hsd : s ≤ |d| := min_le_right _ _
  have hse : s ≤ ε / 2 := min_le_left _ _
  -- the sign claim: (w - V 1) * d < 0
  have hsign : (w - V 1) * d < 0 := by
    by_contra hcon
    have hcon' : 0 ≤ (w - V 1) * d := not_lt.1 hcon
    set τ : ℝ := (w - V 1) / d with hτ
    have hτd : τ * d = w - V 1 := by rw [hτ]; field_simp
    have hτ0 : 0 ≤ τ := by
      rw [hτ]
      rcases lt_or_gt_of_ne hd0 with hneg | hpos
      · exact div_nonneg_of_nonpos (by nlinarith) hneg.le
      · exact div_nonneg (by nlinarith) hpos.le
    have hτ1 : τ ≤ 1 := by
      have : |τ| * |d| = |w - V 1| := by rw [← hτd, abs_mul]
      have hτa : |τ| ≤ 1 := by
        by_contra hh
        have := not_le.1 hh
        nlinarith [abs_nonneg τ]
      exact (le_abs_self τ).trans hτa
    have hmem := hseg (mem_segment_vert h0 hτ0 hτ1)
    have hpt : mkPt (V 0) (V 1 + τ * d) = mkPt (V 0) w := by
      congr 1; linarith
    rw [hpt] at hmem
    exact hmem.2 hW
  -- the point U on the segment, on the other side of V
  set τ0 : ℝ := min 1 (ε / (2 * |d|)) with hτ0
  have hτ0pos : 0 < τ0 := lt_min one_pos (by positivity)
  have hτ01 : τ0 ≤ 1 := min_le_left _ _
  have hτ0e : τ0 * |d| ≤ ε / 2 := by
    have : τ0 ≤ ε / (2 * |d|) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  set U : Plane := mkPt (V 0) (V 1 + τ0 * d) with hU
  have hUseg : U ∈ segment ℝ V V' := mem_segment_vert h0 hτ0pos.le hτ01
  have hUZ : U ∈ Z := hZ.frontier_subset (hseg hUseg)
  have hUball : U ∈ Metric.ball V ε := by
    rw [Metric.mem_ball]
    have h := dist_mkPt_le (V 0) (V 1 + τ0 * d) (V 0) (V 1)
    have hVV : mkPt (V 0) (V 1) = V := mkPt_apply_eq V
    rw [hVV] at h
    have : |V 1 + τ0 * d - V 1| = τ0 * |d| := by
      rw [show V 1 + τ0 * d - V 1 = τ0 * d by ring, abs_mul, abs_of_pos hτ0pos]
    simp only [sub_self, abs_zero, zero_add] at h
    rw [this] at h
    linarith
  have hWball : mkPt (V 0) w ∈ Metric.ball V ε := by
    rw [Metric.mem_ball]
    have h := dist_mkPt_le (V 0) w (V 0) (V 1)
    have hVV : mkPt (V 0) (V 1) = V := mkPt_apply_eq V
    rw [hVV] at h
    simp only [sub_self, abs_zero, zero_add] at h
    linarith
  have hK : Convex ℝ (Z ∩ Metric.ball V ε) := hconv
  have hWK : mkPt (V 0) w ∈ interior (Z ∩ Metric.ball V ε) := by
    rw [interior_inter, Metric.isOpen_ball.interior_eq]
    exact ⟨hW, hWball⟩
  have hUK : U ∈ closure (Z ∩ Metric.ball V ε) := subset_closure ⟨hUZ, hUball⟩
  have hopen := hK.openSegment_interior_closure_subset_interior hWK hUK
  -- V lies in the open segment
  set a : ℝ := w - V 1 with ha
  set b : ℝ := τ0 * d with hb
  have hab : a * b < 0 := by
    have : a * b = τ0 * ((w - V 1) * d) := by rw [ha, hb]; ring
    rw [this]; exact mul_neg_of_pos_of_neg hτ0pos hsign
  have hba : b - a ≠ 0 := by
    intro h
    have : b = a := by linarith
    rw [this] at hab; nlinarith [sq_nonneg a]
  set lam : ℝ := b / (b - a) with hlam
  have hlam1 : 0 < lam ∧ lam < 1 := by
    rcases lt_or_gt_of_ne (show a ≠ 0 by intro h; rw [h] at hab; simp at hab) with han | hap
    · have hbp : 0 < b := by nlinarith
      have hpos : 0 < b - a := by linarith
      exact ⟨div_pos hbp hpos, by rw [hlam, div_lt_one hpos]; linarith⟩
    · have hbn : b < 0 := by nlinarith
      have hneg : b - a < 0 := by linarith
      exact ⟨div_pos_of_neg_of_neg hbn hneg, by rw [hlam, div_lt_one_of_neg hneg]; linarith⟩
  have hVmem : V ∈ openSegment ℝ (mkPt (V 0) w) U := by
    refine ⟨lam, 1 - lam, hlam1.1, by linarith [hlam1.2], by ring, ?_⟩
    ext i; fin_cases i
    · simp [hU]; ring
    · simp only [hU, mkPt_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have : lam * a + (1 - lam) * b = 0 := by
        rw [hlam]; field_simp; ring
      have e1 : lam * w + (1 - lam) * (V 1 + τ0 * d) = V 1 + (lam * a + (1 - lam) * b) := by
        rw [ha, hb]; ring
      show lam * w + (1 - lam) * (V 1 + τ0 * d) = V 1
      rw [e1, this]; ring
  have hVint : V ∈ interior (Z ∩ Metric.ball V ε) := hopen hVmem
  have hVfr : V ∈ frontier Z := hseg (left_mem_segment ℝ V V')
  exact hVfr.2 (interior_mono Set.inter_subset_left hVint)

end Erdos634.Laczkovich.L1990Loc

#print axioms Erdos634.Laczkovich.L1990Loc.no_vertical_segment
