import Erdos634.Draft.LaczPathParityC12

/-!
# Path parity (K), chunk C13: (A) core.  Adjacent tiles have consecutive ranks on a vertical line through a shared point
(NOTE, UNAUDITED).  Credit: Beeson (Lemma 12), Laczkovich, Beeson-Zhang.
-/

open scoped Classical

namespace Erdos634.Draft.LaczPathParityC

open Erdos634.Geometry

theorem squeeze {A K B : Tri} {t : ℝ} (hK : t ∈ Set.Ioo (xlo K) (xhi K)) (h1 : Below A K) (h2 : Below K B)
    {z : Plane} (hzA : z ∈ A.carrier) (hzB : z ∈ B.carrier) (hz : z 0 = t) : False := by
  obtain ⟨P, P', hP, hP', hP0, hP'0, hlt⟩ := section_nondeg K hK
  have a1 := below_y_le h1 hzA hP (by rw [hz, hP0])
  have a2 := below_y_le h1 hzA hP' (by rw [hz, hP'0])
  have b1 := below_y_le h2 hP hzB (by rw [hz, hP0])
  have b2 := below_y_le h2 hP' hzB (by rw [hz, hP'0])
  linarith

theorem not_below_self {T : Tri} {t : ℝ} (ht : t ∈ Set.Ioo (xlo T) (xhi T)) : ¬ Below T T := by
  intro h
  obtain ⟨P, P', hP, hP', hP0, hP'0, hlt⟩ := section_nondeg T ht
  have := below_y_le h hP hP' (by rw [hP0, hP'0])
  have := below_y_le h hP' hP (by rw [hP0, hP'0])
  linarith

theorem rank_adjacent {N : ℕ} (D : Dissection N) {i j : Fin N} (hij : i ≠ j) {t : ℝ}
    (hti : t ∈ Set.Ioo (xlo (D.tile i)) (xhi (D.tile i))) (htj : t ∈ Set.Ioo (xlo (D.tile j)) (xhi (D.tile j)))
    {z : Plane} (hzi : z ∈ (D.tile i).carrier) (hzj : z ∈ (D.tile j).carrier) (hz : z 0 = t)
    (hb : Below (D.tile i) (D.tile j)) : rkT D j t = rkT D i t + 1 := by
  unfold rkT rk
  have hset : Finset.univ.filter (fun k => Below (D.tile k) (D.tile j) ∧ t ∈ Set.Ioo (xlo (D.tile k)) (xhi (D.tile k))) =
      insert i (Finset.univ.filter (fun k => Below (D.tile k) (D.tile i) ∧ t ∈ Set.Ioo (xlo (D.tile k)) (xhi (D.tile k)))) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨hk, htk⟩
      by_cases hki : k = i
      · exact Or.inl hki
      · right
        refine ⟨?_, htk⟩
        rcases below_or_above (D.interiors_disjoint hki) htk hti with h | h
        · exact h
        · exact (squeeze htk h hk hzi hzj hz).elim
    · rintro (rfl | ⟨hk, htk⟩)
      · exact ⟨hb, hti⟩
      · refine ⟨?_, htk⟩
        by_cases hkj : k = j
        · rw [hkj] at hk; exact (not_below_both htj hk hb ⟨z, hzi, hz⟩).elim
        · rcases below_or_above (D.interiors_disjoint hkj) htk htj with h | h
          · exact h
          · exact (squeeze htk h hk hzj hzi hz).elim
  have hnot : i ∉ Finset.univ.filter (fun k => Below (D.tile k) (D.tile i) ∧ t ∈ Set.Ioo (xlo (D.tile k)) (xhi (D.tile k))) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
    intro h; exact absurd h (not_below_self hti)
  rw [hset, Finset.card_insert_of_notMem hnot]

end Erdos634.Draft.LaczPathParityC

#print axioms Erdos634.Draft.LaczPathParityC.rank_adjacent
