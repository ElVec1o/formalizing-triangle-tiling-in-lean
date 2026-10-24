import Erdos634.Draft.BeesonSegWalkA
import Erdos634.Draft.BeesonFan5Walk

/-!
# Interior segment walk, chunk B: whole collinear pieces exactly partitioning `[X, Y]` form a chain (geometric form)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Lemma 8: tiles along an interior segment, west/east adjacency),
Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

`seg_chain_adj`: `n` collinear sub-segments `[P i, Q i] ⊆ [X, Y]` of positive length, pairwise meeting in at most a point, with
lengths summing to `dist X Y` (exactly the output of `BeesonFan5.interior_wall_part` for the tile edges on an interior wall),
form a chain: every endpoint of a piece other than `X`, `Y` is also an endpoint of a DIFFERENT piece (the neighbour on the other side).
-/

open Erdos634.Geometry MeasureTheory Set Erdos634.BeesonFan5 Erdos634.BeesonSegWalk

namespace Erdos634.BeesonSegWalk

theorem seg_chain_adj {ι : Type*} [DecidableEq ι] {X Y : Plane} (hXY : X ≠ Y) (part : Finset ι) (P Q : ι → Plane)
    (hP : ∀ i ∈ part, P i ∈ segment ℝ X Y) (hQ : ∀ i ∈ part, Q i ∈ segment ℝ X Y)
    (hne : ∀ i ∈ part, P i ≠ Q i)
    (hdisj : ∀ i ∈ part, ∀ j ∈ part, i ≠ j → (segment ℝ (P i) (Q i) ∩ segment ℝ (P j) (Q j)).Subsingleton)
    (hsum : ∑ i ∈ part, dist (P i) (Q i) = dist X Y) :
    ∀ i ∈ part, ∀ Z, (Z = P i ∨ Z = Q i) → Z ≠ X → Z ≠ Y →
      ∃ j ∈ part, j ≠ i ∧ (Z = P j ∨ Z = Q j) := by
  classical
  set v : Plane := Y - X with hv
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hXY.symm)
  set a : ι → ℝ := fun i => par X Y (P i) with ha
  set b : ι → ℝ := fun i => par X Y (Q i) with hb
  set l : ι → ℝ := fun i => min (a i) (b i) with hl
  set r : ι → ℝ := fun i => max (a i) (b i) with hr
  have hPe : ∀ i ∈ part, P i = X + a i • v := fun i hi => eq_lineMap_par hXY (hP i hi)
  have hQe : ∀ i ∈ part, Q i = X + b i • v := fun i hi => eq_lineMap_par hXY (hQ i hi)
  have hab : ∀ i ∈ part, a i ≠ b i := by
    intro i hi h
    apply hne i hi
    rw [hPe i hi, hQe i hi, h]
  have hbnd : ∀ i ∈ part, 0 ≤ l i ∧ l i < r i ∧ r i ≤ 1 := by
    intro i hi
    obtain ⟨a0, a1⟩ := par_mem hXY (hP i hi)
    obtain ⟨b0, b1⟩ := par_mem hXY (hQ i hi)
    refine ⟨le_min a0 b0, ?_, max_le a1 b1⟩
    rcases lt_or_gt_of_ne (hab i hi) with h | h
    · simp only [hl, hr, min_eq_left h.le, max_eq_right h.le]; exact h
    · simp only [hl, hr, min_eq_right h.le, max_eq_left h.le]; exact h
  have hmem : ∀ i ∈ part, ∀ θ, l i ≤ θ → θ ≤ r i → X + θ • v ∈ segment ℝ (P i) (Q i) := by
    intro i hi θ h1 h2
    rw [hPe i hi, hQe i hi]
    exact mem_seg_between h1 h2
  have hdisj' : ∀ i ∈ part, ∀ j ∈ part, i ≠ j → r i ≤ l j ∨ r j ≤ l i := by
    intro i hi j hj hij
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    have bi := hbnd i hi
    have bj := hbnd j hj
    have hlt : max (l i) (l j) < min (r i) (r j) :=
      max_lt (lt_min bi.2.1 h2) (lt_min h1 bj.2.1)
    have m1 : ∀ θ, max (l i) (l j) ≤ θ → θ ≤ min (r i) (r j) →
        X + θ • v ∈ segment ℝ (P i) (Q i) ∩ segment ℝ (P j) (Q j) := fun θ t1 t2 =>
      ⟨hmem i hi θ ((le_max_left _ _).trans t1) (t2.trans (min_le_left _ _)),
        hmem j hj θ ((le_max_right _ _).trans t1) (t2.trans (min_le_right _ _))⟩
    have := hdisj i hi j hj hij (m1 _ le_rfl hlt.le) (m1 _ hlt.le le_rfl)
    have h3 : (min (r i) (r j) - max (l i) (l j)) • v = 0 := by
      rw [sub_smul]; exact sub_eq_zero.mpr (add_left_cancel this).symm
    rcases smul_eq_zero.mp h3 with h4 | h4
    · linarith
    · exact absurd h4 (norm_pos_iff.mp hvn)
  have hlen : ∑ i ∈ part, (r i - l i) = 1 := by
    have h1 : ∀ i ∈ part, dist (P i) (Q i) = (r i - l i) * ‖v‖ := by
      intro i hi
      rw [hPe i hi, hQe i hi, dist_param]
      simp only [hl, hr, max_sub_min_eq_abs', hv]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul] at hsum
    have h2 : dist X Y = ‖v‖ := by rw [dist_comm, dist_eq_norm]
    rw [h2] at hsum
    exact (mul_left_eq_self₀.mp hsum).resolve_right hvn.ne'
  have hend : ∀ j ∈ part, (X + l j • v = P j ∨ X + l j • v = Q j) ∧ (X + r j • v = P j ∨ X + r j • v = Q j) := by
    intro j hj
    rcases le_total (a j) (b j) with h | h
    · have e1 : l j = a j := min_eq_left h
      have e2 : r j = b j := max_eq_right h
      rw [e1, e2, ← hPe j hj, ← hQe j hj]; exact ⟨Or.inl rfl, Or.inr rfl⟩
    · have e1 : l j = b j := min_eq_right h
      have e2 : r j = a j := max_eq_left h
      rw [e1, e2, ← hPe j hj, ← hQe j hj]; exact ⟨Or.inr rfl, Or.inl rfl⟩
  intro i hi Z hZ hZX hZY
  have hlr : ∃ t, (t = l i ∨ t = r i) ∧ Z = X + t • v := by
    rcases hZ with rfl | rfl
    · rcases le_total (a i) (b i) with h | h
      · exact ⟨a i, Or.inl (min_eq_left h).symm, hPe i hi⟩
      · exact ⟨a i, Or.inr (max_eq_left h).symm, hPe i hi⟩
    · rcases le_total (a i) (b i) with h | h
      · exact ⟨b i, Or.inr (max_eq_right h).symm, hQe i hi⟩
      · exact ⟨b i, Or.inl (min_eq_right h).symm, hQe i hi⟩
  obtain ⟨t, ht, hZt⟩ := hlr
  have bi := hbnd i hi
  rcases ht with rfl | rfl
  · -- t = l i : predecessor
    have hpos : 0 < l i := by
      rcases bi.1.lt_or_eq with h | h
      · exact h
      · exfalso; apply hZX; rw [hZt, ← h]; simp
    obtain ⟨j, hj, hjr⟩ := seg_pred l r part 1 zero_le_one hbnd hdisj' hlen i hi hpos
    refine ⟨j, hj, ?_, ?_⟩
    · rintro rfl; linarith [bi.2.1]
    · rw [hZt, ← hjr]; exact (hend j hj).2
  · -- t = r i : successor
    have hlt : r i < 1 := by
      rcases bi.2.2.lt_or_eq with h | h
      · exact h
      · exfalso; apply hZY; rw [hZt, h]; simp [hv]
    obtain ⟨j, hj, hjl⟩ := seg_succ l r part 1 zero_le_one hbnd hdisj' hlen i hi hlt
    refine ⟨j, hj, ?_, ?_⟩
    · rintro rfl; linarith [bi.2.1]
    · rw [hZt, ← hjl]; exact (hend j hj).1

end Erdos634.BeesonSegWalk

#print axioms Erdos634.BeesonSegWalk.seg_chain_adj
