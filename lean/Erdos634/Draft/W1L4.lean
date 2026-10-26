import Mathlib
import Erdos634.Draft.W1L1
import Erdos634.Draft.W1L2
import Erdos634.Draft.W1L3
import Erdos634.Draft.BeesonOther633F
import Erdos634.Draft.LaczDM140T53VB
import Erdos634.Draft.LaczFormalDM140T53e
import Erdos634.Draft.LaczFormalL6Wit1
import Erdos634.Draft.W1L4b

/-!
# W1L4: non-vacuity witnesses for the unrestricted Theorems 3, 4, 7c, 9 (W1L1-W1L3)

NOTE, UNAUDITED.  Credit: Laczkovich, Beeson-Rosu, Beeson-Zhang, Bonfioli.  Every hypothesis bundle of `W1Thm3`, `W1Thm4`, `W1Thm7c`, `W1Thm9` is exhibited on a REAL `CongruentDissection N`:
* Thm 3: the scale-2 ladder of the equilateral triangle (`N = 4 > 3`).
* Thm 4: the 30-60-90 triangle (scalene, commensurable) and the isosceles right triangle (both as one-tile dissections).
* Thm 7c: the (30,30,120) triangle as a one-tile dissection, and its altitude split `N = 2` (tile (30,60,90)), where the SECOND alternative of the conclusion holds.
* Thm 9: the kernel-checked 143-tiling (tile (3,5,7), scalene target (39,49,55), irrational angle).
-/

open scoped Classical
open Real Erdos634.Geometry Erdos634.Draft.TheoremPConditional Erdos634.Draft.LaczFormal Erdos634.Draft.BRPFF Erdos634.Laczkovich9
open Erdos634.Draft.W1L1 Erdos634.Draft.W1L2 Erdos634.Draft.W1L3

namespace Erdos634.Draft.W1L4

theorem w1_thm3_witness : ∃ (N : ℕ) (D : CongruentDissection N), Equilateral D ∧ 3 < N ∧ ¬ N.Prime :=
  ⟨_, Erdos634.Draft.LaczFormal.D_i, Erdos634.Draft.LaczFormal.D_i_equilateral, by norm_num,
    w1_thm3 _ _ Erdos634.Draft.LaczFormal.D_i_equilateral (by norm_num)⟩

theorem isoT_self (T : Erdos634.Geometry.Tri) : IsoT (selfDissection T) ↔ IsoSides T := by
  constructor
  · rintro ⟨i, j, hij, h⟩; exact iso_angles_apex T i j hij h
  · rintro ⟨v, hv⟩
    exact ⟨v + 1, v + 2, (by decide : ∀ w : Fin 3, w + 1 ≠ w + 2) v, (iso_sides_iff_angles T v).mp hv⟩

theorem w1_thm4_witness_scalene : ∃ (N : ℕ) (D : CongruentDissection N), CommAngles D.target ∧ ¬ IsoT D ∧ SimilarTM D := by
  obtain ⟨⟨hrat, -, hniso⟩, -⟩ := wit_scalene
  refine ⟨1, selfDissection SC, commAngles_of_rat _ hrat, fun h => hniso ((isoT_self SC).1 h), ?_⟩
  exact w1_thm4 _ _ (commAngles_of_rat _ hrat) (Or.inl fun h => hniso ((isoT_self SC).1 h))

theorem w1_thm4_witness_right_iso : ∃ (N : ℕ) (D : CongruentDissection N), CommAngles D.target ∧ IsoT D ∧
    (∃ k, D.target.angleAt k = Real.pi / 2) ∧ SimilarTM D := by
  obtain ⟨⟨hrat, -, hiso, k, hk⟩, -⟩ := wit_right_iso
  have h1 : IsoT (selfDissection RI) := (isoT_self RI).2 hiso
  exact ⟨1, selfDissection RI, commAngles_of_rat _ hrat, h1, ⟨k, hk⟩,
    w1_thm4 _ _ (commAngles_of_rat _ hrat) (Or.inr ⟨h1, k, hk⟩)⟩

theorem w1_thm7c_witness_first : ∃ (N : ℕ) (D : CongruentDissection N), IsoT D ∧ ¬ Equilateral D ∧ CommAngles D.model ∧ SimilarTM D := by
  obtain ⟨⟨hrat, hne, hiso, -⟩, -⟩ := wit_c2
  have hI : IsoT (selfDissection (witTri 0)) := (isoT_self _).2 hiso
  have hE : ¬ Equilateral (selfDissection (witTri 0)) := fun h => hne ((equilSides_iff_angles _).2 h)
  have hc : CommAngles (selfDissection (witTri 0)).model := commAngles_of_rat _ hrat
  refine ⟨1, selfDissection (witTri 0), hI, hE, hc, ?_⟩
  rcases w1_thm7c _ _ hI hE hc with h | ⟨α, β, ht, hg⟩
  · exact h
  · exact similar_of_angles _ (Equiv.refl _) (fun k => rfl)

/-- the SECOND alternative of the conclusion is realised: the altitude split of the (30,30,120) triangle -/
theorem w1_thm7c_witness_second : ∃ (N : ℕ) (D : CongruentDissection N), IsoT D ∧ ¬ Equilateral D ∧ CommAngles D.model ∧
    ∃ α β : ℝ, TileAngles D α β (Real.pi / 2) ∧ TgtAngles D β β (2 * α) := by
  obtain ⟨hiso, hcomm, h4, h3, -⟩ := witness_any 2
  have e1 : (2 : Fin 3) + 1 = 0 := by decide
  have e2 : (2 : Fin 3) + 2 = 1 := by decide
  rw [e1] at h4 h3
  have hiso' : dist ((witTri 2).pts 2) ((witTri 2).pts 0) = dist ((witTri 2).pts 2) ((witTri 2).pts 1) := by
    have := hiso; rwa [e1, e2] at this
  have hang : (witTri 2).angleAt 0 = (witTri 2).angleAt 1 := by
    have := (iso_sides_iff_angles (witTri 2) 2).mp hiso
    rwa [e1, e2] at this
  obtain ⟨-, -, ⟨D2, hD2, hT2⟩, -⟩ := thm53_c_isosceles (witTri 2) hiso' hcomm h4 h3
  have key : ∀ v : Fin 3, v + 1 ≠ v + 2 := by decide
  have hI : IsoT D2 := ⟨0, 1, by decide, by rw [hD2]; exact hang⟩
  have hE : ¬ Equilateral D2 := fun h => h3 (by have := h 0; rw [hD2] at this; exact this)
  obtain ⟨q, hq⟩ := (commAngles_iff _).1 hcomm 0
  have hc : CommAngles D2.model := by
    rw [commAngles_iff]
    intro l
    obtain ⟨σ, g0, g1, g2⟩ := hT2
    obtain ⟨k, rfl⟩ := σ.surjective l
    fin_cases k
    · exact ⟨q, by simp [g0, hq]⟩
    · exact ⟨1 / 2 - q, by simp [g1, hq]; push_cast; ring⟩
    · exact ⟨1 / 2, by simp [g2]; ring⟩
  refine ⟨2, D2, hI, hE, hc, (witTri 2).angleAt 0 |> fun a => Real.pi / 2 - a, (witTri 2).angleAt 0, ?_, ?_⟩
  · exact hT2.swap
  · have := Erdos634.Draft.LaczFormal.tgt_of_two D2 0 1 (by decide) ((witTri 2).angleAt 0) (by rw [hD2]) (by rw [hD2]; exact hang.symm)
    exact TgtAngles.cast_third this (by ring)


theorem w1_thm9_witness : ∃ D : CongruentDissection 143, ¬ IsoT D ∧ ∃ k, IrrPi (D.model.angleAt k) :=
  Erdos634.Draft.W1L4b.w1_thm9_witness

end Erdos634.Draft.W1L4

#print axioms Erdos634.Draft.W1L4.w1_thm3_witness
#print axioms Erdos634.Draft.W1L4.w1_thm4_witness_scalene
#print axioms Erdos634.Draft.W1L4.w1_thm4_witness_right_iso
#print axioms Erdos634.Draft.W1L4.w1_thm7c_witness_first
#print axioms Erdos634.Draft.W1L4.w1_thm7c_witness_second
