import Erdos634.Draft.LaczPathParityC21

/-!
# Path parity (K), chunk C22: tiles through a vertex whose abscissa is strictly inside their range (NOTE, UNAUDITED)
Credit: Beeson (Lemma 12), Laczkovich, Beeson-Zhang.
`MidAt D V`: tiles containing `V` with `V.0` strictly inside their range.  Each contains a point above or below `V` on the line
(`mid_up_or_down`), not both when `V` is a vertex (`mid_not_both`), and at most one contains a point above, at most one below
(`mid_up_unique`, `mid_down_unique`).
-/

open scoped Classical

namespace Erdos634.Draft.LaczPathParityC

open Erdos634.Geometry

noncomputable def MidAt {N : ℕ} (D : Dissection N) (V : Plane) : Finset (Fin N) :=
  Finset.univ.filter (fun j => V ∈ (D.tile j).carrier ∧ V 0 ∈ Set.Ioo (xlo (D.tile j)) (xhi (D.tile j)))

/-- tile-generic chord lemma. -/
theorem interior_of_updown_tri (T : Tri) {V : Plane} (he : V 0 ∈ Set.Ioo (xlo T) (xhi T))
    (hu : ∃ Q ∈ T.carrier, Q 0 = V 0 ∧ V 1 < Q 1) (hd : ∃ Q ∈ T.carrier, Q 0 = V 0 ∧ Q 1 < V 1) :
    V ∈ interior T.carrier := by
  obtain ⟨R, hR, hR0⟩ := interior_at_abscissa T he
  obtain ⟨Q, hQ, hQ0, hQ1⟩ := hu
  obtain ⟨Q', hQ', hQ'0, hQ'1⟩ := hd
  rcases lt_trichotomy (V 1) (R 1) with h | h | h
  · have hden : 0 < R 1 - Q' 1 := by linarith
    set a : ℝ := (V 1 - Q' 1) / (R 1 - Q' 1) with ha
    have ha0 : 0 < a := div_pos (by linarith) hden
    have ha1 : 0 ≤ 1 - a := by rw [sub_nonneg, ha, div_le_one hden]; linarith
    have := T.convex.combo_interior_self_mem_interior hR hQ' (a := a) (b := 1 - a) ha0 ha1 (by ring)
    convert this using 1
    apply ext_plane
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rw [hR0, hQ'0]; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ha]; field_simp; ring
  · have : V = R := ext_plane (by rw [hR0]) h
    rw [this]; exact hR
  · have hden : 0 < Q 1 - R 1 := by linarith
    set a : ℝ := (Q 1 - V 1) / (Q 1 - R 1) with ha
    have ha0 : 0 < a := div_pos (by linarith) hden
    have ha1 : 0 ≤ 1 - a := by rw [sub_nonneg, ha, div_le_one hden]; linarith
    have := T.convex.combo_interior_self_mem_interior hR hQ (a := a) (b := 1 - a) ha0 ha1 (by ring)
    convert this using 1
    apply ext_plane
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rw [hR0, hQ0]; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ha]; field_simp; ring

theorem mid_up_or_down {N : ℕ} (D : Dissection N) {V : Plane} {j : Fin N} (hj : j ∈ MidAt D V) :
    (∃ Q ∈ (D.tile j).carrier, Q 0 = V 0 ∧ V 1 < Q 1) ∨ (∃ Q ∈ (D.tile j).carrier, Q 0 = V 0 ∧ Q 1 < V 1) := by
  simp only [MidAt, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  obtain ⟨P, P', hP, hP', hP0, hP'0, hlt⟩ := section_nondeg (D.tile j) hj.2
  by_cases h : V 1 < P' 1
  · exact Or.inl ⟨P', hP', by rw [hP'0], h⟩
  · exact Or.inr ⟨P, hP, by rw [hP0], by linarith⟩

theorem mid_not_both {N : ℕ} (D : Dissection N) {V : Plane} (hV : V ∈ cornerPts D) {j : Fin N} (hj : j ∈ MidAt D V)
    (hu : ∃ Q ∈ (D.tile j).carrier, Q 0 = V 0 ∧ V 1 < Q 1) (hd : ∃ Q ∈ (D.tile j).carrier, Q 0 = V 0 ∧ Q 1 < V 1) : False := by
  simp only [MidAt, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  have hint := interior_of_updown_tri (D.tile j) hj.2 hu hd
  obtain ⟨m, -, hm⟩ := Finset.mem_biUnion.mp hV
  obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hm
  -- V = (D.tile m).pts k
  by_cases hmj : m = j
  · subst hmj
    rw [← hk] at hint
    exact Erdos634.Geometry.Dissection.target_vertex_not_interior (D.tile m) k hint
  · have hVm : V ∈ closure (interior (D.tile m).carrier) := by
      rw [(D.tile m).convex.closure_interior_eq_closure_of_nonempty_interior (D.tile m).interior_nonempty,
        (D.tile m).isCompact.isClosed.closure_eq, ← hk]
      exact subset_convexHull ℝ _ ⟨k, rfl⟩
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hVm _ isOpen_interior hint
    exact Set.disjoint_left.1 (D.interiors_disjoint hmj) hy2 hy1

theorem mid_up_unique {N : ℕ} (D : Dissection N) {V : Plane} {j j' : Fin N} (hj : j ∈ MidAt D V) (hj' : j' ∈ MidAt D V)
    (hu : ∃ Q ∈ (D.tile j).carrier, Q 0 = V 0 ∧ V 1 < Q 1) (hu' : ∃ Q ∈ (D.tile j').carrier, Q 0 = V 0 ∧ V 1 < Q 1) :
    j = j' := by
  by_contra hne
  simp only [MidAt, Finset.mem_filter, Finset.mem_univ, true_and] at hj hj'
  obtain ⟨Q, hQ, hQ0, hQ1⟩ := hu
  obtain ⟨Q', hQ', hQ'0, hQ'1⟩ := hu'
  rcases below_or_above (D.interiors_disjoint hne) hj.2 hj'.2 with h | h
  · have := below_y_le h hQ hj'.1 hQ0; linarith
  · have := below_y_le h hQ' hj.1 hQ'0; linarith

theorem mid_down_unique {N : ℕ} (D : Dissection N) {V : Plane} {j j' : Fin N} (hj : j ∈ MidAt D V) (hj' : j' ∈ MidAt D V)
    (hu : ∃ Q ∈ (D.tile j).carrier, Q 0 = V 0 ∧ Q 1 < V 1) (hu' : ∃ Q ∈ (D.tile j').carrier, Q 0 = V 0 ∧ Q 1 < V 1) :
    j = j' := by
  by_contra hne
  simp only [MidAt, Finset.mem_filter, Finset.mem_univ, true_and] at hj hj'
  obtain ⟨Q, hQ, hQ0, hQ1⟩ := hu
  obtain ⟨Q', hQ', hQ'0, hQ'1⟩ := hu'
  rcases below_or_above (D.interiors_disjoint hne) hj.2 hj'.2 with h | h
  · have := below_y_le h hj.1 hQ' (by rw [hQ'0]); linarith
  · have := below_y_le h hj'.1 hQ (by rw [hQ0]); linarith

end Erdos634.Draft.LaczPathParityC

#print axioms Erdos634.Draft.LaczPathParityC.mid_not_both
