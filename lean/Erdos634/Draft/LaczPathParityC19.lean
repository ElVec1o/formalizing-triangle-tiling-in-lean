import Erdos634.Draft.LaczPathParityC18

/-!
# Path parity (K), chunk C19: tiles with an endpoint at the abscissa of a vertex, and the per-vertex count (NOTE, UNAUDITED)
Credit: Beeson (Lemma 12), Laczkovich, Beeson-Zhang.  `ExtAt D V`: tiles `j` containing `V` with `V.0` an extreme abscissa of `j`.
`count_below_ext`: for a tile `i` with `V.0` in its open range, the number of `j` in `ExtAt V` below `i` is `|ExtAt V|` if `i` has a point
strictly above `V` on the vertical line, and `0` otherwise.
-/

open scoped Classical

namespace Erdos634.Draft.LaczPathParityC

open Erdos634.Geometry

noncomputable def ExtAt {N : ℕ} (D : Dissection N) (V : Plane) : Finset (Fin N) :=
  Finset.univ.filter (fun j => V ∈ (D.tile j).carrier ∧ (V 0 = xlo (D.tile j) ∨ V 0 = xhi (D.tile j)))

theorem ext_below_or_above {N : ℕ} (D : Dissection N) {V : Plane} {i j : Fin N} (hj : j ∈ ExtAt D V)
    (hi : V 0 ∈ Set.Ioo (xlo (D.tile i)) (xhi (D.tile i))) : j ≠ i ∧ (Below (D.tile j) (D.tile i) ∨ Below (D.tile i) (D.tile j)) := by
  simp only [ExtAt, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  obtain ⟨hjV, hje⟩ := hj
  have hji : j ≠ i := by
    rintro rfl
    rcases hje with h | h
    · linarith [hi.1]
    · linarith [hi.2]
  refine ⟨hji, ?_⟩
  have hlj := xlo_lt_xhi (D.tile j)
  have hli := xlo_lt_xhi (D.tile i)
  rcases hje with h | h
  · set t' := V 0 + min (xhi (D.tile j) - V 0) (xhi (D.tile i) - V 0) / 2 with ht'
    have hm : 0 < min (xhi (D.tile j) - V 0) (xhi (D.tile i) - V 0) :=
      lt_min (by linarith) (by linarith [hi.2])
    have h1 := min_le_left (xhi (D.tile j) - V 0) (xhi (D.tile i) - V 0)
    have h2 := min_le_right (xhi (D.tile j) - V 0) (xhi (D.tile i) - V 0)
    exact below_or_above (D.interiors_disjoint hji) (t := t') ⟨by linarith, by linarith⟩ ⟨by linarith [hi.1], by linarith⟩
  · set t' := V 0 - min (V 0 - xlo (D.tile j)) (V 0 - xlo (D.tile i)) / 2 with ht'
    have hm : 0 < min (V 0 - xlo (D.tile j)) (V 0 - xlo (D.tile i)) :=
      lt_min (by linarith) (by linarith [hi.1])
    have h1 := min_le_left (V 0 - xlo (D.tile j)) (V 0 - xlo (D.tile i))
    have h2 := min_le_right (V 0 - xlo (D.tile j)) (V 0 - xlo (D.tile i))
    exact below_or_above (D.interiors_disjoint hji) (t := t') ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith [hi.2]⟩

theorem count_below_ext {N : ℕ} (D : Dissection N) (V : Plane) (i : Fin N)
    (hi : V 0 ∈ Set.Ioo (xlo (D.tile i)) (xhi (D.tile i))) :
    (Finset.filter (fun j => Below (D.tile j) (D.tile i)) (ExtAt D V)).card =
      if (∃ Q ∈ (D.tile i).carrier, Q 0 = V 0 ∧ V 1 < Q 1) then (ExtAt D V).card else 0 := by
  split_ifs with hup
  · obtain ⟨Q, hQ, hQ0, hQ1⟩ := hup
    have : Finset.filter (fun j => Below (D.tile j) (D.tile i)) (ExtAt D V) = ExtAt D V := by
      apply Finset.filter_true_of_mem
      intro j hj
      obtain ⟨-, h | h⟩ := ext_below_or_above D hj hi
      · exact h
      · have hjV := (Finset.mem_filter.1 hj).2.1
        have := below_y_le h hQ hjV hQ0
        linarith
    rw [this]
  · push_neg at hup
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j hj hb
    obtain ⟨P, P', hP, hP', hP0, hP'0, hlt⟩ := section_nondeg (D.tile i) (show V 0 ∈ _ from hi)
    have hjV := (Finset.mem_filter.1 hj).2.1
    have a1 := below_y_le hb hjV hP (by rw [hP0])
    have a2 := below_y_le hb hjV hP' (by rw [hP'0])
    have := hup P' hP' hP'0
    linarith

end Erdos634.Draft.LaczPathParityC

#print axioms Erdos634.Draft.LaczPathParityC.count_below_ext
