import Erdos634.Draft.LaczPathParityC11

/-!
# Path parity (K), chunk C12: vertical sections of a tile are nondegenerate inside the abscissa range; trichotomy of two tiles on a
common vertical line (NOTE, UNAUDITED).  Credit: Beeson (Lemma 12), Laczkovich, Beeson-Zhang.
-/

namespace Erdos634.Draft.LaczPathParityC

open Erdos634.Geometry

theorem exists_vertex_x_eq_lo (T : Tri) : ∃ k, T.pts k 0 = xlo T := by
  unfold xlo
  rcases min_choice (min (T.pts 0 0) (T.pts 1 0)) (T.pts 2 0) with h | h <;> rw [h]
  · rcases min_choice (T.pts 0 0) (T.pts 1 0) with h' | h' <;> rw [h']
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

theorem exists_vertex_x_eq_hi (T : Tri) : ∃ k, T.pts k 0 = xhi T := by
  unfold xhi
  rcases max_choice (max (T.pts 0 0) (T.pts 1 0)) (T.pts 2 0) with h | h <;> rw [h]
  · rcases max_choice (T.pts 0 0) (T.pts 1 0) with h' | h' <;> rw [h']
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

theorem interior_pt_between (T : Tri) {m v : Plane} (hm : m ∈ interior T.carrier) (hv : v ∈ T.carrier) {t : ℝ}
    (h : (m 0 ≤ t ∧ t < v 0) ∨ (v 0 < t ∧ t ≤ m 0)) : ∃ P ∈ interior T.carrier, P 0 = t := by
  have hne : v 0 - m 0 ≠ 0 := by rcases h with h | h <;> intro e <;> linarith [h.1, h.2]
  set a : ℝ := (v 0 - t) / (v 0 - m 0) with ha
  have ha0 : 0 < a := by
    rcases h with h | h
    · exact div_pos (by linarith [h.2]) (by linarith [h.1, h.2])
    · exact div_pos_of_neg_of_neg (by linarith [h.1]) (by linarith [h.1, h.2])
  have hb0 : 0 ≤ 1 - a := by
    rcases h with h | h
    · rw [sub_nonneg, ha, div_le_one (by linarith [h.1, h.2])]; linarith [h.1]
    · rw [sub_nonneg, ha, div_le_one_of_neg (by linarith [h.1, h.2])]; linarith [h.2]
  refine ⟨a • m + (1 - a) • v, T.convex.combo_interior_self_mem_interior hm hv ha0 hb0 (by ring), ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ha]
  field_simp
  ring

theorem interior_at_abscissa (T : Tri) {t : ℝ} (ht : t ∈ Set.Ioo (xlo T) (xhi T)) :
    ∃ P ∈ interior T.carrier, P 0 = t := by
  obtain ⟨m, hm⟩ := T.interior_nonempty
  obtain ⟨hm1, hm2⟩ := interior_x_mem T hm
  rcases lt_trichotomy t (m 0) with h | h | h
  · obtain ⟨k, hk⟩ := exists_vertex_x_eq_lo T
    exact interior_pt_between T hm (subset_convexHull ℝ _ ⟨k, rfl⟩) (Or.inr ⟨by rw [hk]; exact ht.1, h.le⟩)
  · exact ⟨m, hm, h.symm⟩
  · obtain ⟨k, hk⟩ := exists_vertex_x_eq_hi T
    exact interior_pt_between T hm (subset_convexHull ℝ _ ⟨k, rfl⟩) (Or.inl ⟨h.le, by rw [hk]; exact ht.2⟩)

/-- a nondegenerate vertical section: two points of the tile on the line `x = t`, one strictly above the other. -/
theorem section_nondeg (T : Tri) {t : ℝ} (ht : t ∈ Set.Ioo (xlo T) (xhi T)) :
    ∃ P Q : Plane, P ∈ T.carrier ∧ Q ∈ T.carrier ∧ P 0 = t ∧ Q 0 = t ∧ P 1 < Q 1 := by
  obtain ⟨P, hP, hP0⟩ := interior_at_abscissa T ht
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior P hP
  refine ⟨P, P + (ε / 2) • (EuclideanSpace.single 1 (1 : ℝ) : Plane), interior_subset hP, ?_, hP0, ?_, ?_⟩
  · apply interior_subset (hball _)
    rw [Metric.mem_ball, dist_eq_norm]
    simp [norm_smul, abs_of_pos hε]; linarith
  · simp [hP0]
  · simp; linarith

/-- on a vertical line both tiles meet in their open ranges, one is below the other. -/
theorem below_or_above {T U : Tri} (h : Disjoint (interior T.carrier) (interior U.carrier)) {t : ℝ}
    (ht : t ∈ Set.Ioo (xlo T) (xhi T)) (hu : t ∈ Set.Ioo (xlo U) (xhi U)) : Below T U ∨ Below U T := by
  rcases below_total h with h1 | h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr h1
  · exfalso; linarith [ht.2, hu.1]
  · exfalso; linarith [hu.2, ht.1]

/-- not both: a tile is nondegenerate on the line. -/
theorem not_below_both {T U : Tri} {t : ℝ} (ht : t ∈ Set.Ioo (xlo T) (xhi T)) (h1 : Below T U) (h2 : Below U T)
    (hU : ∃ Q ∈ U.carrier, Q 0 = t) : False := by
  obtain ⟨P, P', hP, hP', hP0, hP'0, hlt⟩ := section_nondeg T ht
  obtain ⟨Q, hQ, hQ0⟩ := hU
  have a1 := below_y_le h1 hP hQ (by rw [hP0, hQ0])
  have a2 := below_y_le h1 hP' hQ (by rw [hP'0, hQ0])
  have b1 := below_y_le h2 hQ hP (by rw [hP0, hQ0])
  have b2 := below_y_le h2 hQ hP' (by rw [hP'0, hQ0])
  linarith

end Erdos634.Draft.LaczPathParityC

#print axioms Erdos634.Draft.LaczPathParityC.section_nondeg
#print axioms Erdos634.Draft.LaczPathParityC.not_below_both
