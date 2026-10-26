import Mathlib
import Erdos634.Draft.BRPFF
import Erdos634.Draft.BRPFH
import Erdos634.Draft.LaczFormal4e
import Erdos634.Draft.LaczFormalClassifyAll

/-!
# W1L3: printed Theorem 9 of Beeson-Rosu (corollary of Laczkovich DM 140 Thm 4.1), UNRESTRICTED (every `N`, no primality, no Lemma P)

NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995), Thm 4.1), Michael Beeson and Rosu (arXiv 2607.23453 v3, Thm 9), Beeson-Zhang, Bonfioli, Paliy, Herdt.
Formalization debt, not progress on the /goal outcomes.

Proved DIRECTLY from the Lean theorem `LaczFormal4.thm41_sim` (Laczkovich Thm 4.1 for similar pieces, hence for `CongruentDissection N`, any `N`) by the printed reduction
"adding the requirement that T is not isosceles removes the isosceles cases": no primality, no `LemmaCFinal`, no Lemma P.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.Draft.TheoremPConditional Erdos634.Draft.LaczFormal Erdos634.Draft.BRPFF
open Erdos634.Draft.LaczFormal4 (T3 Out)

namespace Erdos634.Draft.W1L3

/-- **Printed Theorem 9, unrestricted.** -/
def W1Thm9 : Prop := ∀ (N : ℕ) (D : CongruentDissection N),
  ¬ IsoT D → (∃ k, IrrPi (D.model.angleAt k)) →
  SimilarTM D ∨
  (∃ α β : ℝ, 3 * α + 2 * β = Real.pi ∧ TileAngles D α β (2 * α + β) ∧
    (TgtAngles D α (2 * α) (2 * β) ∨ TgtAngles D (2 * α) β (α + β))) ∨
  (∃ α β : ℝ, 3 * α + 3 * β = Real.pi ∧ TileAngles D α β (2 * Real.pi / 3) ∧
    (TgtAngles D α (2 * α) (3 * β) ∨ TgtAngles D α (2 * β) (2 * α + β) ∨
     TgtAngles D α (α + β) (α + 2 * β) ∨ TgtAngles D (2 * α) (2 * β) (α + β)))

theorem tgt_of_t3 {N : ℕ} (D : CongruentDissection N) (ρ : Equiv.Perm (Fin 3)) {x y z : ℝ}
    (h : T3 (D.target.angleAt (ρ 0)) (D.target.angleAt (ρ 1)) (D.target.angleAt (ρ 2)) x y z) : TgtAngles D x y z := by
  rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · exact ⟨ρ, h0, h1, h2⟩
  · refine ⟨ρ * Equiv.swap 1 2, ?_, ?_, ?_⟩
    · rw [Equiv.Perm.mul_apply, show (Equiv.swap (1 : Fin 3) 2) 0 = 0 by decide]; exact h0
    · rw [Equiv.Perm.mul_apply, show (Equiv.swap (1 : Fin 3) 2) 1 = 2 by decide]; exact h2
    · rw [Equiv.Perm.mul_apply, show (Equiv.swap (1 : Fin 3) 2) 2 = 1 by decide]; exact h1
  · refine ⟨ρ * Equiv.swap 0 1, ?_, ?_, ?_⟩
    · rw [Equiv.Perm.mul_apply, show (Equiv.swap (0 : Fin 3) 1) 0 = 1 by decide]; exact h1
    · rw [Equiv.Perm.mul_apply, show (Equiv.swap (0 : Fin 3) 1) 1 = 0 by decide]; exact h0
    · rw [Equiv.Perm.mul_apply, show (Equiv.swap (0 : Fin 3) 1) 2 = 2 by decide]; exact h2
  · refine ⟨ρ * (Equiv.swap 0 1 * Equiv.swap 0 2), ?_, ?_, ?_⟩
    · rw [Equiv.Perm.mul_apply, show ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2 : Equiv.Perm (Fin 3))) 0 = 2 by decide]; exact h2
    · rw [Equiv.Perm.mul_apply, show ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2 : Equiv.Perm (Fin 3))) 1 = 0 by decide]; exact h0
    · rw [Equiv.Perm.mul_apply, show ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2 : Equiv.Perm (Fin 3))) 2 = 1 by decide]; exact h1
  · refine ⟨ρ * (Equiv.swap 0 2 * Equiv.swap 0 1), ?_, ?_, ?_⟩
    · rw [Equiv.Perm.mul_apply, show ((Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3))) 0 = 1 by decide]; exact h1
    · rw [Equiv.Perm.mul_apply, show ((Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3))) 1 = 2 by decide]; exact h2
    · rw [Equiv.Perm.mul_apply, show ((Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3))) 2 = 0 by decide]; exact h0
  · refine ⟨ρ * Equiv.swap 0 2, ?_, ?_, ?_⟩
    · rw [Equiv.Perm.mul_apply, show (Equiv.swap (0 : Fin 3) 2) 0 = 2 by decide]; exact h2
    · rw [Equiv.Perm.mul_apply, show (Equiv.swap (0 : Fin 3) 2) 1 = 1 by decide]; exact h1
    · rw [Equiv.Perm.mul_apply, show (Equiv.swap (0 : Fin 3) 2) 2 = 0 by decide]; exact h0

theorem TgtAngles.cast_third {N : ℕ} {D : CongruentDissection N} {x y z z' : ℝ} (h : TgtAngles D x y z) (e : z = z') :
    TgtAngles D x y z' := e ▸ h

theorem tgt_swap01 {N : ℕ} {D : CongruentDissection N} {x y z : ℝ} (h : TgtAngles D x y z) : TgtAngles D y x z := by
  obtain ⟨σ, h0, h1, h2⟩ := h
  refine ⟨σ * Equiv.swap 0 1, ?_, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, show (Equiv.swap (0 : Fin 3) 1) 0 = 1 by decide]; exact h1
  · rw [Equiv.Perm.mul_apply, show (Equiv.swap (0 : Fin 3) 1) 1 = 0 by decide]; exact h0
  · rw [Equiv.Perm.mul_apply, show (Equiv.swap (0 : Fin 3) 1) 2 = 2 by decide]; exact h2

theorem iso_of_tgt_eq {N : ℕ} {D : CongruentDissection N} {x y z : ℝ} (h : TgtAngles D x y z)
    (he : x = y ∨ x = z ∨ y = z) : IsoT D := by
  obtain ⟨σ, h0, h1, h2⟩ := h
  rcases he with e | e | e
  · exact ⟨σ 0, σ 1, σ.injective.ne (by decide), by rw [h0, h1, e]⟩
  · exact ⟨σ 0, σ 2, σ.injective.ne (by decide), by rw [h0, h2, e]⟩
  · exact ⟨σ 1, σ 2, σ.injective.ne (by decide), by rw [h1, h2, e]⟩

theorem w1_thm9 : W1Thm9 := by
  intro N D hni hirr
  have hnot : ¬ ∀ l, ∃ q : ℚ, (Erdos634.Draft.LaczFormal4.toSimRD D.toRegion).model.angleAt l = q * Real.pi := by
    intro h; obtain ⟨k, hk⟩ := hirr; exact hk (h k)
  obtain ⟨σ, ρ, hout⟩ := Erdos634.Draft.LaczFormal4.thm41_sim (Erdos634.Draft.LaczFormal4.toSimRD D.toRegion)
    D.target rfl hnot
  have hout' : Out (D.model.angleAt (σ 0)) (D.model.angleAt (σ 1)) (D.model.angleAt (σ 2))
      (D.target.angleAt (ρ 0)) (D.target.angleAt (ρ 1)) (D.target.angleAt (ρ 2)) := hout
  clear hout
  have hsum := Erdos634.Draft.BRPFH.model_sum_perm D σ
  have hM : TileAngles D (D.model.angleAt (σ 0)) (D.model.angleAt (σ 1)) (D.model.angleAt (σ 2)) := ⟨σ, rfl, rfl, rfl⟩
  generalize D.model.angleAt (σ 0) = a at *
  generalize D.model.angleAt (σ 1) = b at *
  generalize D.model.angleAt (σ 2) = c at *
  rcases hout' with h | ⟨hg, h⟩ | ⟨ha, h⟩ | ⟨hg, h⟩ | ⟨hb, hg, h⟩ | ⟨hg, h⟩
  · exact Or.inl (similar_of_same_angles D hM (tgt_of_t3 D ρ h))
  · exact absurd (iso_of_tgt_eq (tgt_of_t3 D ρ h) (Or.inl rfl)) hni
  · exact absurd (iso_of_tgt_eq (tgt_of_t3 D ρ h) (Or.inl rfl)) hni
  · exact absurd (iso_of_tgt_eq (tgt_of_t3 D ρ h) (Or.inl rfl)) hni
  · have hrel : 3 * a + 2 * b = Real.pi := by linarith
    have hM' : TileAngles D a b (2 * a + b) := hM.cast rfl rfl (by linarith)
    right; left
    refine ⟨a, b, hrel, hM', ?_⟩
    rcases h with h | h | h | h | h
    · exact absurd (iso_of_tgt_eq (tgt_of_t3 D ρ h) (Or.inl rfl)) hni
    · exact absurd (iso_of_tgt_eq (tgt_of_t3 D ρ h) (Or.inl rfl)) hni
    · exact Or.inl (tgt_of_t3 D ρ h)
    · exact absurd (iso_of_tgt_eq (tgt_of_t3 D ρ h) (Or.inr (Or.inr rfl))) hni
    · exact Or.inr (tgt_swap01 (tgt_of_t3 D ρ h))
  · have hrel : 3 * a + 3 * b = Real.pi := by linarith
    right; right
    refine ⟨a, b, hrel, hM.cast rfl rfl hg, ?_⟩
    rcases h with h | h | h | h | h | h
    · exact absurd (iso_of_tgt_eq (tgt_of_t3 D ρ h) (Or.inl rfl)) hni
    · exact Or.inl (TgtAngles.cast_third (tgt_of_t3 D ρ h) (by linarith))
    · exact Or.inr (Or.inl (tgt_of_t3 D ρ h))
    · exact Or.inr (Or.inr (Or.inl (tgt_of_t3 D ρ h)))
    · exact Or.inr (Or.inr (Or.inr (tgt_of_t3 D ρ h)))
    · exact absurd (iso_of_tgt_eq (tgt_of_t3 D ρ h) (Or.inl rfl)) hni

theorem citedThm9_of_w1 (h : W1Thm9) : CitedThm9 := fun N D _ _ _ hni hirr => h N D hni hirr

end Erdos634.Draft.W1L3

#print axioms Erdos634.Draft.W1L3.w1_thm9
