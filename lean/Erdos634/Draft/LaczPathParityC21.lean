import Erdos634.Draft.LaczPathParityC20

/-!
# Path parity (K), chunk C21: up/down classification of a vertex; a vertex with points of the target above and below on its vertical
line is interior (NOTE, UNAUDITED).  Credit: Beeson (Lemma 12), Laczkovich, Beeson-Zhang.
-/

open scoped Classical

namespace Erdos634.Draft.LaczPathParityC

open Erdos634.Geometry

def Up {N : ℕ} (D : Dissection N) (V : Plane) : Prop := ∃ Q ∈ D.target.carrier, Q 0 = V 0 ∧ V 1 < Q 1
def Down {N : ℕ} (D : Dissection N) (V : Plane) : Prop := ∃ Q ∈ D.target.carrier, Q 0 = V 0 ∧ Q 1 < V 1

theorem tile_sub_target {N : ℕ} (D : Dissection N) (i : Fin N) : (D.tile i).carrier ⊆ D.target.carrier := by
  rw [← D.covers]; exact Set.subset_iUnion (fun i => (D.tile i).carrier) i

theorem tile_range_sub_target {N : ℕ} (D : Dissection N) (i : Fin N) {t : ℝ}
    (ht : t ∈ Set.Ioo (xlo (D.tile i)) (xhi (D.tile i))) : t ∈ Set.Ioo (xlo D.target) (xhi D.target) := by
  obtain ⟨k1, hk1⟩ := exists_vertex_x_eq_lo (D.tile i)
  obtain ⟨k2, hk2⟩ := exists_vertex_x_eq_hi (D.tile i)
  have a := carrier_x_mem _ (tile_sub_target D i (subset_convexHull ℝ _ ⟨k1, rfl⟩))
  have b := carrier_x_mem _ (tile_sub_target D i (subset_convexHull ℝ _ ⟨k2, rfl⟩))
  rw [hk1] at a; rw [hk2] at b
  exact ⟨by linarith [ht.1, a.1], by linarith [ht.2, b.2]⟩

theorem interior_of_up_down {N : ℕ} (D : Dissection N) {V : Plane} (hV : V ∈ D.target.carrier)
    (he : V 0 ∈ Set.Ioo (xlo D.target) (xhi D.target)) (hu : Up D V) (hd : Down D V) : V ∈ interior D.target.carrier := by
  obtain ⟨R, hR, hR0⟩ := interior_at_abscissa D.target he
  obtain ⟨Q, hQ, hQ0, hQ1⟩ := hu
  obtain ⟨Q', hQ', hQ'0, hQ'1⟩ := hd
  rcases lt_trichotomy (V 1) (R 1) with h | h | h
  · -- V strictly between Q' and R
    have hden : 0 < R 1 - Q' 1 := by linarith
    set a : ℝ := (V 1 - Q' 1) / (R 1 - Q' 1) with ha
    have ha0 : 0 < a := div_pos (by linarith) hden
    have ha1 : 0 ≤ 1 - a := by rw [sub_nonneg, ha, div_le_one hden]; linarith
    have := D.target.convex.combo_interior_self_mem_interior hR hQ' (a := a) (b := 1 - a) ha0 ha1 (by ring)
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
    have := D.target.convex.combo_interior_self_mem_interior hR hQ (a := a) (b := 1 - a) ha0 ha1 (by ring)
    convert this using 1
    apply ext_plane
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rw [hR0, hQ0]; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ha]; field_simp; ring

theorem up_or_down {N : ℕ} (D : Dissection N) {V : Plane} (he : V 0 ∈ Set.Ioo (xlo D.target) (xhi D.target)) :
    Up D V ∨ Down D V := by
  obtain ⟨P, P', hP, hP', hP0, hP'0, hlt⟩ := section_nondeg D.target he
  by_cases h : V 1 < P' 1
  · exact Or.inl ⟨P', hP', hP'0, h⟩
  · exact Or.inr ⟨P, hP, hP0, by linarith⟩

end Erdos634.Draft.LaczPathParityC

#print axioms Erdos634.Draft.LaczPathParityC.interior_of_up_down
