import Mathlib
import Erdos634.Draft.L1990LocB
import Erdos634.Draft.L1990LocF

/-!
# Laczkovich, Combinatorica 10 (1990), Lemma 3 for non-convex P -- leaf LocG: local convexity and persistence at every frontier point on the line

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Lemma 3), Beeson-Zhang.

Steps 2 and 3 of `internal working notes`, from `EdgeData` and `VertOK`:
`local_convex_frontier`: at a vertex this is (CV); at a non-vertex edge point it is the half-plane classification (`local_halfplane_convex`).
`persist_frontier`: sections of `Z` stay inside every window around a frontier point on the line, for all small horizontal shifts.
-/

namespace Erdos634.Laczkovich.L1990Loc

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Laczkovich.L1990NC2 Erdos634.Laczkovich.L1990F4b

theorem mem_segment_of_param {P Q q : Plane} {s : ℝ} (h0 : q 0 = P 0 + s * (Q 0 - P 0)) (h1 : q 1 = P 1 + s * (Q 1 - P 1))
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : q ∈ segment ℝ P Q := by
  refine ⟨1 - s, s, by linarith, hs0, by ring, ?_⟩
  apply plane_ext
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rw [h0]; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rw [h1]; ring

theorem param_of_ori {P Q q : Plane} (hPQ : P ≠ Q) (h : oriL P Q q = 0) :
    ∃ s : ℝ, q 0 = P 0 + s * (Q 0 - P 0) ∧ q 1 = P 1 + s * (Q 1 - P 1) := by
  have hN : 0 < (Q 0 - P 0) ^ 2 + (Q 1 - P 1) ^ 2 := by
    by_contra hc
    have h0 : Q 0 - P 0 = 0 := by nlinarith [sq_nonneg (Q 0 - P 0), sq_nonneg (Q 1 - P 1)]
    have h1 : Q 1 - P 1 = 0 := by nlinarith [sq_nonneg (Q 0 - P 0), sq_nonneg (Q 1 - P 1)]
    exact hPQ (plane_ext (by linarith) (by linarith))
  unfold oriL at h
  refine ⟨((Q 0 - P 0) * (q 0 - P 0) + (Q 1 - P 1) * (q 1 - P 1)) / ((Q 0 - P 0) ^ 2 + (Q 1 - P 1) ^ 2), ?_, ?_⟩
  · field_simp
    linear_combination (-(Q 1 - P 1)) * h
  · field_simp
    linear_combination ((Q 0 - P 0)) * h

theorem interior_param {P Q p : Plane} (hp : p ∈ segment ℝ P Q) (h1 : p ≠ P) (h2 : p ≠ Q) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ p 0 = P 0 + t * (Q 0 - P 0) ∧ p 1 = P 1 + t * (Q 1 - P 1) := by
  obtain ⟨t, ht0, ht1, e0, e1⟩ := seg_coords hp
  refine ⟨t, lt_of_le_of_ne ht0 ?_, lt_of_le_of_ne ht1 ?_, e0, e1⟩
  · intro h; apply h1; apply plane_ext <;> simp [e0, e1, ← h]
  · intro h; apply h2; apply plane_ext
    · rw [e0, h]; ring
    · rw [e1, h]; ring

theorem isClosed_segment' (P Q : Plane) : IsClosed (segment ℝ P Q) := by
  rw [segment_eq_image]
  exact (isCompact_Icc.image (by fun_prop)).isClosed

theorem oriL_seg {P Q q : Plane} (h : q ∈ segment ℝ P Q) : oriL P Q q = 0 := by
  obtain ⟨s, _, _, e0, e1⟩ := seg_coords h
  unfold oriL
  rw [e0, e1]; ring

theorem local_convex_frontier {ι : Type} [Finite ι] {Z : Set Plane} (hZ : IsClosed Z) {P Q : ι → Plane} (ed : EdgeData Z P Q)
    {x1 : ℝ} (hV : ∀ i, VertOK Z x1 (P i) ∧ VertOK Z x1 (Q i)) {y : ℝ} (hy : mkPt x1 y ∈ frontier Z) :
    ∃ ε : ℝ, 0 < ε ∧ Convex ℝ (Z ∩ Metric.ball (mkPt x1 y) ε) := by
  by_cases hvert : ∃ i, mkPt x1 y = P i ∨ mkPt x1 y = Q i
  · obtain ⟨i, hi | hi⟩ := hvert
    · obtain ⟨⟨ε, hε, hc⟩, _⟩ := (hV i).1 (by rw [← hi]; simp)
      exact ⟨ε, hε, by rw [hi]; exact hc⟩
    · obtain ⟨⟨ε, hε, hc⟩, _⟩ := (hV i).2 (by rw [← hi]; simp)
      exact ⟨ε, hε, by rw [hi]; exact hc⟩
  · have hnv : ∀ i, mkPt x1 y ≠ P i ∧ mkPt x1 y ≠ Q i := fun i =>
      ⟨fun h => hvert ⟨i, Or.inl h⟩, fun h => hvert ⟨i, Or.inr h⟩⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (ed.front hy)
    obtain ⟨t, ht0, ht1, hp0, hp1⟩ := interior_param hi (hnv i).1 (hnv i).2
    set U : Set Plane := ⋃ j ∈ {j : ι | j ≠ i}, segment ℝ (P j) (Q j) with hU
    have hUc : IsClosed U := (Set.toFinite _).isClosed_biUnion fun j _ => isClosed_segment' _ _
    have hpU : mkPt x1 y ∉ U := by
      intro h
      obtain ⟨j, hj, hjm⟩ := Set.mem_iUnion₂.1 h
      rcases ed.meet i j _ (Ne.symm hj) hi hjm with h' | h'
      · exact (hnv i).1 h'
      · exact (hnv i).2 h'
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hUc.isOpen_compl _ hpU
    set m : ℝ := min t (1 - t) with hm
    have hm0 : 0 < m := lt_min ht0 (by linarith)
    have hd0 : 0 < dist (P i) (Q i) := dist_pos.2 (ed.nd i)
    refine ⟨min r (m * dist (P i) (Q i)), lt_min hr (mul_pos hm0 hd0), ?_⟩
    apply local_halfplane_convex (P i) (Q i)
    · intro q hq hqf
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (ed.front hqf)
      by_cases hji : j = i
      · subst hji; exact oriL_seg hj
      · exfalso
        have hqr : q ∈ Metric.ball (mkPt x1 y) r := Metric.ball_subset_ball (min_le_left _ _) hq
        exact hrU hqr (Set.mem_biUnion hji hj)
    · intro q hq hori
      obtain ⟨s, hs0, hs1⟩ := param_of_ori (ed.nd i) hori
      have hdist : dist q (mkPt x1 y) < m * dist (P i) (Q i) := lt_of_lt_of_le (Metric.mem_ball.1 hq) (min_le_right _ _)
      have hsq : dist q (mkPt x1 y) ^ 2 = (s - t) ^ 2 * dist (P i) (Q i) ^ 2 := by
        have e1 := dist_sq_mkPt (q 0) (q 1) x1 y
        rw [mkPt_apply_eq q] at e1
        have e2 := dist_sq_mkPt (P i 0) (P i 1) (Q i 0) (Q i 1)
        rw [mkPt_apply_eq (P i), mkPt_apply_eq (Q i)] at e2
        rw [e1, e2, hs0, hs1]
        simp only [mkPt_zero, mkPt_one] at hp0 hp1 ⊢
        have h0 : x1 = P i 0 + t * (Q i 0 - P i 0) := by simpa using hp0
        have h1 : y = P i 1 + t * (Q i 1 - P i 1) := by simpa using hp1
        rw [h0, h1]; ring
      have hbig : ∀ s' : ℝ, (s' < 0 ∨ 1 < s') → m ≤ |s' - t| := by
        intro s' hs'
        rcases hs' with h | h
        · rw [abs_of_neg (by linarith)]; linarith [min_le_left t (1 - t)]
        · rw [abs_of_pos (by linarith)]; linarith [min_le_right t (1 - t)]
      have hseg : 0 ≤ s ∧ s ≤ 1 := by
        by_contra hcon
        have hc' : s < 0 ∨ 1 < s := by
          by_contra h2
          apply hcon
          constructor <;> by_contra h3 <;> apply h2 <;> [left; right] <;> linarith
        have hb := hbig s hc'
        have : (m * dist (P i) (Q i)) ^ 2 ≤ dist q (mkPt x1 y) ^ 2 := by
          rw [hsq]
          have h2 : m ^ 2 ≤ (s - t) ^ 2 := by
            rw [← sq_abs (s - t)]; exact pow_le_pow_left₀ hm0.le hb 2
          nlinarith [sq_nonneg (dist (P i) (Q i))]
        have h3 : dist q (mkPt x1 y) ^ 2 < (m * dist (P i) (Q i)) ^ 2 :=
          pow_lt_pow_left₀ hdist dist_nonneg two_ne_zero
        linarith
      exact (ed.seg_front i |>.trans hZ.frontier_subset) (mem_segment_of_param hs0 hs1 hseg.1 hseg.2)

theorem persist_frontier {ι : Type} [Finite ι] {Z : Set Plane} (hZ : IsClosed Z) {P Q : ι → Plane} (ed : EdgeData Z P Q)
    {x1 : ℝ} (hV : ∀ i, VertOK Z x1 (P i) ∧ VertOK Z x1 (Q i)) {y : ℝ} (hy : mkPt x1 y ∈ frontier Z) {η : ℝ} (hη : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ ∀ h : ℝ, |h| < d → ∃ y', |y' - y| < η ∧ mkPt (x1 + h) y' ∈ Z := by
  have vert : ∀ V : Plane, V 0 = x1 → V 1 = y → VertOK Z x1 V → ∃ d : ℝ, 0 < d ∧ ∀ h : ℝ, |h| < d →
      ∃ y', |y' - y| < η ∧ mkPt (x1 + h) y' ∈ Z := by
    intro V hV0 hV1 hok
    obtain ⟨_, hVS⟩ := hok hV0
    obtain ⟨t, ht1, ht2, hti⟩ := hVS (y - η) (y + η) (by rw [hV1]; linarith) (by rw [hV1]; linarith)
    obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.1 isOpen_interior _ hti
    refine ⟨r, hr, fun h hh => ⟨t, abs_lt.2 ⟨by linarith, by linarith⟩, interior_subset (hrb ?_)⟩⟩
    rw [Metric.mem_ball]
    have := dist_mkPt_le (x1 + h) t x1 t
    simp only [sub_self, abs_zero, add_zero, add_sub_cancel_left] at this
    exact lt_of_le_of_lt this hh
  by_cases hvert : ∃ i, mkPt x1 y = P i ∨ mkPt x1 y = Q i
  · obtain ⟨i, hi | hi⟩ := hvert
    · exact vert (P i) (by rw [← hi]; simp) (by rw [← hi]; simp) (hV i).1
    · exact vert (Q i) (by rw [← hi]; simp) (by rw [← hi]; simp) (hV i).2
  · have hnv : ∀ i, mkPt x1 y ≠ P i ∧ mkPt x1 y ≠ Q i := fun i =>
      ⟨fun h => hvert ⟨i, Or.inl h⟩, fun h => hvert ⟨i, Or.inr h⟩⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (ed.front hy)
    obtain ⟨t, ht0, ht1, hp0, hp1⟩ := interior_param hi (hnv i).1 (hnv i).2
    simp only [mkPt_zero, mkPt_one] at hp0 hp1
    have hw : Q i 0 - P i 0 ≠ 0 := sub_ne_zero.2 (edge_nonvert hZ ed i (hV i).1 hi)
    set w : ℝ := Q i 0 - P i 0 with hwdef
    set σ : ℝ := (Q i 1 - P i 1) / w with hσ
    set m : ℝ := min t (1 - t) with hm
    have hm0 : 0 < m := lt_min ht0 (by linarith)
    have hwabs : 0 < |w| := abs_pos.2 hw
    refine ⟨min (m * |w|) (η / (|σ| + 1)), lt_min (mul_pos hm0 hwabs) (div_pos hη (by positivity)), fun h hh => ?_⟩
    have hh1 : |h| < m * |w| := lt_of_lt_of_le hh (min_le_left _ _)
    have hh2 : |h| < η / (|σ| + 1) := lt_of_lt_of_le hh (min_le_right _ _)
    have hsh : |h / w| < m := by
      rw [abs_div, div_lt_iff₀ hwabs]; exact hh1
    have hs0 : 0 ≤ t + h / w := by
      have := (abs_lt.1 hsh).1; have := min_le_left t (1 - t); linarith
    have hs1 : t + h / w ≤ 1 := by
      have := (abs_lt.1 hsh).2; have := min_le_right t (1 - t); linarith
    refine ⟨y + σ * h, ?_, ?_⟩
    · rw [add_sub_cancel_left, abs_mul]
      have : |σ| * |h| ≤ (|σ| + 1) * |h| := by nlinarith [abs_nonneg h]
      have h3 : (|σ| + 1) * |h| < η := by
        rw [lt_div_iff₀ (by positivity)] at hh2; linarith
      linarith
    · apply hZ.frontier_subset
      apply ed.seg_front i
      refine mem_segment_of_param (s := t + h / w) ?_ ?_ hs0 hs1
      · simp only [mkPt_zero]; rw [← hwdef]; field_simp; linarith
      · simp only [mkPt_one]
        rw [hσ, hp1]
        field_simp
        ring

end Erdos634.Laczkovich.L1990Loc

#print axioms Erdos634.Laczkovich.L1990Loc.local_convex_frontier
#print axioms Erdos634.Laczkovich.L1990Loc.persist_frontier
