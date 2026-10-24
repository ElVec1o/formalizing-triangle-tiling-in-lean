-- Draft/LaczFormalThm33wit1.lean -- NON-VACUITY of `sincomm_irr_family` / `thm33_only_if` (Laczkovich DCG 48 (2012), Thm 3.3 only-if, irrational family): the hypotheses
-- (Equilateral D, alpha with IrrPi, gamma in {pi/3, 2pi/3}, TileAngles D alpha beta gamma) are WITNESSED by the two certified equilateral dissections already in the corpus:
--   N = 1440 (tile 3360*(5,8,7), cos alpha = 11/14, gamma = pi/3, `G3CSixtyControl.D`) and N = 1215 (tile 1890*(3,5,7), cos alpha = 13/14, gamma = 2pi/3, `G3CEqui135Control.D`).
-- Each is a genuine `CongruentDissection` (reflections allowed, not edge to edge); `sincomm_irr_family` is instantiated on it and returns the three Comm statements.  NOTE, UNAUDITED.
-- Credit: Laczkovich (DCG 48 (2012), Thm 3.3), Beeson-Rosu, Beeson-Zhang.
import Erdos634.Draft.LaczFormalThm33iii3

open scoped Classical Fin.NatCast
open Erdos634.Draft.TheoremPConditional
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal Erdos634.Draft.LaczFormal.RG Erdos634.Draft.LaczFormal.Thm21

namespace Erdos634.Draft.LaczFormal.RG

/-- Generic packaging: any equilateral dissection with an irrational tile angle witnesses the `sincomm_irr_family` hypotheses and conclusion. -/
theorem sincomm_irr_family_inst {N : ℕ} (D : CongruentDissection N) (hE : Equilateral D) (hirr : ∃ k, IrrPi (D.model.angleAt k)) :
    ∃ (α β γ : ℝ), IrrPi α ∧ (γ = Real.pi / 3 ∨ γ = 2 * Real.pi / 3) ∧ TileAngles D α β γ ∧
      (Comm (Real.sin α) (Real.sin β) ∧ Comm (Real.sin β) (Real.sin γ) ∧ Comm (Real.sin α) (Real.sin γ)) := by
  rcases equilateral_tile_irr D hE hirr with ⟨a, ha, h⟩ | ⟨a, ha, h⟩
  · exact ⟨a, _, _, ha, Or.inl rfl, h, sincomm_irr_family D hE ha (Or.inl rfl) h⟩
  · exact ⟨a, _, _, ha, Or.inr rfl, h, sincomm_irr_family D hE ha (Or.inr rfl) h⟩

theorem sincomm_irr_family_wit_1215 :
    ∃ (N : ℕ) (D : CongruentDissection N), Equilateral D ∧ ∃ (α β γ : ℝ), IrrPi α ∧ (γ = Real.pi / 3 ∨ γ = 2 * Real.pi / 3) ∧ TileAngles D α β γ ∧
      (Comm (Real.sin α) (Real.sin β) ∧ Comm (Real.sin β) (Real.sin γ) ∧ Comm (Real.sin α) (Real.sin γ)) := by
  obtain ⟨N, D, hE, k, hk⟩ := equilateral_tile_irr_witness_120
  exact ⟨N, D, hE, sincomm_irr_family_inst D hE ⟨k, hk⟩⟩

/-- Same for the `N = 1440` dissection (tile `(5,8,7)`). -/
theorem sincomm_irr_family_wit_1440 :
    ∃ (N : ℕ) (D : CongruentDissection N), Equilateral D ∧ ∃ (α β γ : ℝ), IrrPi α ∧ (γ = Real.pi / 3 ∨ γ = 2 * Real.pi / 3) ∧ TileAngles D α β γ ∧
      (Comm (Real.sin α) (Real.sin β) ∧ Comm (Real.sin β) (Real.sin γ) ∧ Comm (Real.sin α) (Real.sin γ)) := by
  obtain ⟨N, D, hE, k, hk⟩ := equilateral_tile_irr_witness_60
  exact ⟨N, D, hE, sincomm_irr_family_inst D hE ⟨k, hk⟩⟩

/-- `thm33_only_if` is non-vacuous: it applies to the two certified equilateral dissections. -/
theorem thm33_only_if_wit :
    ∃ (N : ℕ) (D : CongruentDissection N), Equilateral D ∧ (∃ k, IrrPi (D.model.angleAt k)) ∧ Thm33Only D := by
  obtain ⟨N, D, hE, k, hk⟩ := equilateral_tile_irr_witness_60
  exact ⟨N, D, hE, ⟨k, hk⟩, thm33_only_if D hE⟩

end Erdos634.Draft.LaczFormal.RG

#print axioms Erdos634.Draft.LaczFormal.RG.sincomm_irr_family_wit_1215
#print axioms Erdos634.Draft.LaczFormal.RG.sincomm_irr_family_wit_1440
#print axioms Erdos634.Draft.LaczFormal.RG.thm33_only_if_wit
