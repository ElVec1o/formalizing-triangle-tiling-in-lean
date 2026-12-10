import Mathlib
import Erdos634.Draft.Wk40C
import Erdos634.Draft.LaczFormalThm33if3
import Erdos634.Draft.LaczFormalRGRelabel

/-!
# Wk40D: DCG 48 (2012), Theorem 2.1 (iv), existence for every NON-equilateral admissible tile and every regular triangle

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, Theorem 2.1 (iv), p. 334-335, which cites Discrete Math. 140 (1995), Theorem 3.1); framework `LaczFormalThm21Def`:
Beeson, Beeson-Zhang.

Construction.  The DISSECTION is the one of Laczkovich's DM 140 Theorem 3.1 (`LaczThm33If.thm33_if_iii`), transported to the given regular triangle `P` by a similarity
(`Wk40C.transport_explicit`) and re-labelled so that the model has the angles `alpha, beta, gamma` at the vertices `0, 1, 2`.  The new point (not in the print): the REGULARITY of that
tiling does not need the construction.  At a point `X` of the triangle the corner angles, together with `pi` or `2 pi` for tiles with `X` inside an edge or inside the tile, add up to the
local angle of the triangle (`Dissection.sum_localAngle_eq`), a rational multiple of `pi`; since `gamma` is a rational multiple of `pi` and `beta = pi - alpha - gamma`, this gives
`(a0 - a1) alpha in Q pi`, and `alpha` is not in `Q pi` (`Wk40A.not_rat_pi`, Niven's theorem), so `a0 = a1`.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.TilePlacement Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal.RG
  Erdos634.LaczThm33If Erdos634.Draft.TheoremPConditional EuclideanGeometry Erdos634.LaczL35

namespace Erdos634.Draft.Wk40

theorem thm21_exist_iv_gen (P : ConvPoly 3) (hside : ∀ i, P.side i = P.side 0)
    (α β γ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hsum : α + β + γ = Real.pi)
    (hγ : γ = Real.pi / 3 ∨ γ = 2 * Real.pi / 3)
    (hab : Comm (Real.sin α) (Real.sin β)) (hbg : Comm (Real.sin β) (Real.sin γ)) (hag : Comm (Real.sin α) (Real.sin γ))
    (hne : ¬ (α = Real.pi / 3 ∧ β = Real.pi / 3)) :
    ∃ (N : ℕ) (T : PolyTiling N 3), T.P = P ∧ RegularPQ T.C ∧ angleAt T.C.model 0 = α ∧ angleAt T.C.model 1 = β ∧
      angleAt T.C.model 2 = γ := by
  have hpi := Real.pi_pos
  have hγpos : 0 < γ := by rcases hγ with h | h <;> rw [h] <;> linarith
  obtain ⟨T', hcar, hang, -⟩ := poly3_tri P hside
  obtain ⟨N, D, hE, σ, hσ0, hσ1, hσ2⟩ := thm33_if_iii α β γ hα hβ hγpos hsum hγ hab hbg hag
  have e1 : ∠ (D.target.pts 0) (D.target.pts 1) (D.target.pts 2) = ∠ (T'.pts 0) (T'.pts 1) (T'.pts 2) := by
    rw [ang1, ang1]; exact (hE 1).trans (hang 1).symm
  have e2 : ∠ (D.target.pts 1) (D.target.pts 2) (D.target.pts 0) = ∠ (T'.pts 1) (T'.pts 2) (T'.pts 0) := by
    rw [ang2, ang2]; exact (hE 2).trans (hang 2).symm
  obtain ⟨r, hr, φ, D', hcar', hmod, -⟩ := transport_explicit D T' e1 e2
  obtain ⟨τ, hτ⟩ := angle_perm_of_congruent hmod
  have h3 : ∀ i, angleAt D.model (σ i) = ![α, β, γ] i := by
    intro i; fin_cases i
    · exact hσ0
    · exact hσ1
    · exact hσ2
  have hρ : ∀ v, angleAt D'.model v = ![α, β, γ] ((τ.trans σ.symm) v) := by
    intro v
    rw [← hτ v, scale_ang D.model r hr]
    have := h3 (σ.symm (τ v))
    rwa [Equiv.apply_symm_apply] at this
  set ρ : Equiv.Perm (Fin 3) := τ.trans σ.symm with hρdef
  let D'' := D'.relabelModel ρ.symm
  have hang'' : ∀ j, angleAt D''.model j = ![α, β, γ] j := by
    intro j
    have h0 : angleAt D''.model j = angleAt D'.model (ρ.symm j) := relabel_angleAt D'.toRegion ρ.symm j
    rw [h0, hρ, Equiv.apply_symm_apply]
  have hreg : RegularPQ D''.toRegion := by
    refine regularPQ_of_irrational D'' ?_ ?_ ?_
    · rw [hang'' 0]
      exact not_rat_pi α β γ hα hβ hγpos hsum hγ hag hbg hne
    · refine ⟨if γ = Real.pi / 3 then 1 / 3 else 2 / 3, ?_⟩
      rw [hang'' 2]
      show γ = _
      rcases hγ with h | h
      · rw [if_pos h]; push_cast; rw [h]; ring
      · have : γ ≠ Real.pi / 3 := by rw [h]; intro h'; linarith
        rw [if_neg this]; push_cast; rw [h]; ring
    · intro X
      have e : D''.target.localAngle X = T'.localAngle X := localAngle_eq_of_carrier_eq D'.target T' hcar' X
      rw [e]
      exact localAngle_equi T' hang X
  have hregion : D''.toRegion.region = P.carrier := hcar'.trans hcar
  refine ⟨N, ⟨D''.toRegion, P, hregion⟩, rfl, hreg, ?_, ?_, ?_⟩
  · exact hang'' 0
  · exact hang'' 1
  · exact hang'' 2

end Erdos634.Draft.Wk40
