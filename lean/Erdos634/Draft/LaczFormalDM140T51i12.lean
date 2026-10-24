-- Draft/LaczFormalDM140T51i12.lean -- Laczkovich (Discrete Math. 140 (1995)) Thm 5.3, part 2: `shape_cases` (the shapes of the pieces of a similar dissection of a non-equilateral
--   triangle with rational angles, from the printed Thm 5.1 `thm51_similar`) and `thm53_sT_le_four`: `s(T) <= 4`.
--   `sSet T` = the similarity classes (angle multisets) of the models of dissections of `T` into pieces similar to the model (`SimRD`, any N); `sT T` its cardinality.
-- NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 5.3), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDM140T51i11

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.RG Erdos634.TilePlacement
open Erdos634.Draft.LaczFormal4 (T3 Out)
open Erdos634.Draft.LaczFormal4.T51d (Out51)
open Erdos634.Draft.LaczFormal.T51i4 (Case7)
open Erdos634.Draft.LaczFormal.T51i11
open Erdos634.Laczkovich9 (shape shape_perm angle_sum3 eq_of_two_pairs not_all_eq)

namespace Erdos634.Draft.LaczFormal.T51i12

variable {N : ℕ}

theorem T3_ms {a0 a1 a2 x y z : ℝ} (h : T3 a0 a1 a2 x y z) : ({a0, a1, a2} : Multiset ℝ) = {x, y, z} := by
  unfold T3 at h
  rcases h with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ <;>
    (rw [e0, e1, e2]; try (ext s; simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; split_ifs <;> omega))

theorem T3_twice (f : Fin 3 → ℝ) {α z : ℝ} (h : T3 (f 0) (f 1) (f 2) α α z) :
    ∃ i j : Fin 3, i ≠ j ∧ f i = α ∧ f j = α := by
  unfold T3 at h
  rcases h with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩
  · exact ⟨0, 1, by decide, e0, e1⟩
  · exact ⟨0, 2, by decide, e0, e2⟩
  · exact ⟨0, 1, by decide, e0, e1⟩
  · exact ⟨0, 2, by decide, e0, e2⟩
  · exact ⟨1, 2, by decide, e1, e2⟩
  · exact ⟨1, 2, by decide, e1, e2⟩

theorem sum_perm3 (S : Tri) (σ : Equiv.Perm (Fin 3)) :
    S.angleAt (σ 0) + S.angleAt (σ 1) + S.angleAt (σ 2) = Real.pi := by
  have := Equiv.sum_comp σ (fun k => S.angleAt k)
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at this
  linarith [Erdos634.Laczkovich9.angle_sum3 S]

theorem model_rational (D : SimRD N) (T : Tri) (hreg : D.region = T.carrier) (hrat : ∀ k, Rt (T.angleAt k))
    (hne : ∃ k, T.angleAt k ≠ Real.pi / 3) : ∀ l, Rt (D.model.angleAt l) := by
  by_contra hnot
  have hnot' : ¬ ∀ l, ∃ q : ℚ, D.model.angleAt l = q * Real.pi := fun h => hnot h
  obtain ⟨σ, ρ, hO⟩ := Erdos634.Draft.LaczFormal4.thm41_sim D T hreg hnot'
  have hne' : ¬ (T.angleAt (ρ 0) = Real.pi / 3 ∧ T.angleAt (ρ 1) = Real.pi / 3 ∧ T.angleAt (ρ 2) = Real.pi / 3) := by
    rintro ⟨e0, e1, e2⟩
    obtain ⟨k, hk⟩ := hne
    apply hk
    have : ∀ i, T.angleAt (ρ i) = Real.pi / 3 := by intro i; fin_cases i <;> assumption
    simpa using this (ρ.symm k)
  have := rt_of_out (sum_perm3 D.model σ) (hrat _) (hrat _) (hrat _) hne' hO
  apply hnot
  intro l
  have hall : ∀ i, Rt (D.model.angleAt (σ i)) := by
    intro i; fin_cases i
    · exact this.1
    · exact this.2.1
    · exact this.2.2
  simpa using hall (σ.symm l)

end Erdos634.Draft.LaczFormal.T51i12

#print axioms Erdos634.Draft.LaczFormal.T51i12.model_rational
