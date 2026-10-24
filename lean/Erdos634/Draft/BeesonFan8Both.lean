import Erdos634.Draft.BeesonFan8Relabel

/-!
# SpokeLabels 8, part 14: `lemma31_Qnoncorner` for the other orientation of Tile 1 (beta at the END of the oriented c edge)

NOTE, UNAUDITED.  Credit: Beeson-Rosu Lemma 31, Beeson, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

Relabel Tile 1 by the transposition of `k₁` and `k₁+2` (`relabelCD`): the c edge keeps its index `k₁+2`, its start and end are exchanged, `R = pts (k₁+1)` is fixed.
All hypotheses of `lemma31_Qnoncorner` transport (`localAngle_relabel`, carriers unchanged).
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.SideWall

namespace Erdos634.Draft.BeesonFan

variable {N : ℕ}

def swp (k : Fin 3) : Equiv.Perm (Fin 3) := Equiv.swap k (k + 2)

theorem swap_key : ∀ k j : Fin 3, swp k j = swp k (j + 1) + 1 := by unfold swp; decide
theorem swap_key2 : ∀ k j : Fin 3, swp k (j + 1) = k + 2 → j = k + 2 := by unfold swp; decide

theorem swp_one : ∀ k : Fin 3, swp k (k + 1) = k + 1 := by unfold swp; decide

theorem lemma31_Qnoncorner_end (hN : 0 < N) (D : CongruentDissection N) (k : Fin 3) (hγ : Real.pi / 2 < mA D 2)
    (hirr : ¬ ∃ q : ℚ, mA D 0 = (q : ℝ) * mA D 1)
    (hnoA : ∀ i, (D.tile i).localAngle (D.target.pts k) ≠ mA D 2)
    (hnoC : ∀ i, (D.tile i).localAngle (D.target.pts (k + 1)) ≠ mA D 2)
    (i₁ : Fin N) (k₁ : Fin 3)
    (hgP : wallFun D.target k ((D.tile i₁).pts k₁) = 0) (hgQ : wallFun D.target k ((D.tile i₁).pts (k₁ + 2)) = 0)
    (hgR : wallFun D.target k ((D.tile i₁).pts (k₁ + 1)) < 0)
    (hone : ∀ i j, wallFun D.target k ((D.tile i).pts j) = 0 → wallFun D.target k ((D.tile i).pts (j + 1)) = 0 →
      dist ((D.tile i).pts j) ((D.tile i).pts (j + 1)) = dist (D.model.pts 0) (D.model.pts 1) → i = i₁ ∧ j = k₁ + 2)
    (hc1 : dist ((D.tile i₁).pts (k₁ + 2)) ((D.tile i₁).pts (k₁ + 2 + 1)) = dist (D.model.pts 0) (D.model.pts 1))
    (hβ : (D.tile i₁).localAngle ((D.tile i₁).pts k₁) = mA D 1)
    (hQnc : (D.tile i₁).pts k₁ ∉ Set.range D.target.pts)
    (hPfr : (D.tile i₁).pts (k₁ + 2) ∈ frontier D.target.carrier)
    (hab : dist (D.model.pts 1) (D.model.pts 2) < dist (D.model.pts 0) (D.model.pts 2))
    (hbc : dist (D.model.pts 0) (D.model.pts 2) < dist (D.model.pts 0) (D.model.pts 1)) : False := by
  classical
  have e3 : ∀ x : Fin 3, x + 2 + 1 = x := by decide
  have hτ1 : swp k₁ k₁ = k₁ + 2 := by unfold swp; exact Equiv.swap_apply_left _ _
  have hτ2 : swp k₁ (k₁ + 2) = k₁ := by unfold swp; exact Equiv.swap_apply_right _ _
  have hτ3 : swp k₁ (k₁ + 1) = k₁ + 1 := swp_one k₁
  have hT : (relabelCD D i₁ (swp k₁)).tile i₁ = relabelTri (D.tile i₁) (swp k₁) := relabelCD_tile_self D i₁ _
  have hp : ∀ j, ((relabelCD D i₁ (swp k₁)).tile i₁).pts j = (D.tile i₁).pts (swp k₁ j) := fun j => by rw [hT]; rfl
  refine lemma31_Qnoncorner hN (relabelCD D i₁ (swp k₁)) k hγ hirr ?_ ?_ i₁ k₁ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hab hbc
  · intro i
    by_cases h : i = i₁
    · subst h; rw [hT, localAngle_relabel]; exact hnoA i
    · rw [relabelCD_tile_ne D i₁ (swp k₁) h]; exact hnoA i
  · intro i
    by_cases h : i = i₁
    · subst h; rw [hT, localAngle_relabel]; exact hnoC i
    · rw [relabelCD_tile_ne D i₁ (swp k₁) h]; exact hnoC i
  · show wallFun D.target k (((relabelCD D i₁ (swp k₁)).tile i₁).pts k₁) = 0
    rw [hp, hτ1]; exact hgQ
  · show wallFun D.target k (((relabelCD D i₁ (swp k₁)).tile i₁).pts (k₁ + 2)) = 0
    rw [hp, hτ2]; exact hgP
  · show wallFun D.target k (((relabelCD D i₁ (swp k₁)).tile i₁).pts (k₁ + 1)) < 0
    rw [hp, hτ3]; exact hgR
  · intro i j h1 h2 h3
    by_cases hi : i = i₁
    · subst hi
      simp only [hp] at h1 h2 h3
      have hk := swap_key k₁ j
      have h1' : wallFun D.target k ((D.tile i).pts (swp k₁ (j + 1) + 1)) = 0 := by rw [← hk]; exact h1
      have h3' : dist ((D.tile i).pts (swp k₁ (j + 1))) ((D.tile i).pts (swp k₁ (j + 1) + 1)) = dist (D.model.pts 0) (D.model.pts 1) := by
        rw [← hk, dist_comm]; exact h3
      obtain ⟨-, hj0⟩ := hone i (swp k₁ (j + 1)) h2 h1' h3'
      exact ⟨rfl, swap_key2 k₁ j hj0⟩
    · have h1' : wallFun D.target k ((D.tile i).pts j) = 0 := by rw [relabelCD_tile_ne D i₁ (swp k₁) hi] at h1; exact h1
      have h2' : wallFun D.target k ((D.tile i).pts (j + 1)) = 0 := by rw [relabelCD_tile_ne D i₁ (swp k₁) hi] at h2; exact h2
      have h3' : dist ((D.tile i).pts j) ((D.tile i).pts (j + 1)) = dist (D.model.pts 0) (D.model.pts 1) := by
        rw [relabelCD_tile_ne D i₁ (swp k₁) hi] at h3; exact h3
      exact absurd (hone i j h1' h2' h3').1 hi
  · show dist (((relabelCD D i₁ (swp k₁)).tile i₁).pts (k₁ + 2)) (((relabelCD D i₁ (swp k₁)).tile i₁).pts (k₁ + 2 + 1)) = dist (D.model.pts 0) (D.model.pts 1)
    rw [hp, hp, e3, hτ2, hτ1, dist_comm]
    rw [e3] at hc1; exact hc1
  · show ((relabelCD D i₁ (swp k₁)).tile i₁).localAngle (((relabelCD D i₁ (swp k₁)).tile i₁).pts (k₁ + 2)) = mA D 1
    rw [hT, localAngle_relabel]
    simp only [relabelTri_pts, hτ2]; exact hβ
  · show (_ : Plane) ∉ Set.range D.target.pts
    rw [hp, hτ2]; exact hQnc
  · show (_ : Plane) ∈ frontier D.target.carrier
    rw [hp, hτ1]; exact hPfr

end Erdos634.Draft.BeesonFan

#print axioms Erdos634.Draft.BeesonFan.lemma31_Qnoncorner_end
