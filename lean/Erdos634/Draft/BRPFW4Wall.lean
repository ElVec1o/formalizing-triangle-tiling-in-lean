import Mathlib
import Erdos634.Draft.BRPFW4Fan
import Erdos634.Draft.BRPFW4Sector1
import Erdos634.Draft.ThmDWallFan
import Erdos634.Draft.ThmDWallEdge

/-!
# BRPF W4, session S4 (Lemma 33, part 1): the fan at a wall point and the residue inside a universe, for the paper's tile

NOTE, UNAUDITED.  Credit: Michael Beeson and Rosu (Lemma 33), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.  Formalization debt.
The tile-independent wall geometry (`WestCover`, `wall_hcov`, `wall_radius`, `wall_east_sum`, `westCover_of_edge`, `ThmDWall`, `ThmDWallEdge`) is imported; `pinfan_wallB` and `residue_alpha_inB`
are the paper-tile versions of `ThmDWallFan.pinfan_wall` and `residue_alpha_in` (counts `FanB`, atoms `atoms_sector`).
-/

open scoped Classical
open Metric MeasureTheory Erdos634.Geometry Erdos634.Draft.APrimeSeat1 Erdos634.Draft.ThmDHalf Erdos634.Draft.ThmDRun

namespace Erdos634.Draft.BRPFW4

variable {N : ℕ}

theorem pinfan_wallB (D : CongruentDissection N) {α β : ℝ} (h3 : 3 * α + 2 * β = Real.pi)
    (H1 : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (hα : 0 < α) (hβ : 0 < β)
    (hA0 : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hA1 : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hA2 : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = 2 * α + β)
    {Φ : Plane →ₗ[ℝ] ℝ} {u : Plane} {κ : ℝ} (hκ : 0 < κ) (hu : u ≠ 0)
    (hcross : ∀ y, cross u y = κ * Φ y) {P : Plane} (hP : P ∈ interior D.target.carrier)
    (hW : WestCover D.toDissection Φ P)
    (tW tE : Fin N) (hWE : tW ≠ tE)
    (hWe : ∀ i, Φ P ≤ Φ ((D.tile tW).pts i)) (hEe : ∀ i, Φ P ≤ Φ ((D.tile tE).pts i)) (a a' : Ang)
    (hWa : (D.tile tW).localAngle P = angValB α β a) (hEa : (D.tile tE).localAngle P = angValB α β a') :
    ∃ m : Cnt, FanB (Cnt.add (Cnt.add a.cnt a'.cnt) m) := by
  obtain ⟨r0, hr0, hball, hcov⟩ := wall_radius hκ hu hcross hP hW
  refine farside_fan_vertexB D.toDissection D.model (fun i => (D.tiles_congruent i).symm) h3 H1 hα hβ hA0 hA1 hA2
    P u hu hr0 hball hcov tW tE hWE ?_ ?_ a a' hWa hEa
  · exact carrier_subset_of_pts (convex_leftHP P u) _ (fun k => (leftHP_iff_Phi hκ hcross P _).mpr (hWe k))
  · exact carrier_subset_of_pts (convex_leftHP P u) _ (fun k => (leftHP_iff_Phi hκ hcross P _).mpr (hEe k))

theorem residue_alpha_inB {N : ℕ} (D : Dissection N) (model : Tri)
    (hcong : ∀ i, model.Congruent (D.tile i)) {α β γ : ℝ}
    (h3 : 3 * α + 2 * β = Real.pi) (hγ : γ = 2 * α + β) (H1 : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (hα : 0 < α) (hβ : 0 < β)
    (hA0 : cornerAngle (model.pts 1) (model.pts 0) (model.pts 2) = α)
    (hA1 : cornerAngle (model.pts 2) (model.pts 1) (model.pts 0) = β)
    (hA2 : cornerAngle (model.pts 0) (model.pts 2) (model.pts 1) = γ) {x : Plane} {Θ : ℝ} (hΘ : α < Θ)
    (U : Finset (Fin N)) (htot : ∑ i ∈ U, (D.tile i).localAngle x = Θ)
    (S : Finset (Fin N)) (hSU : S ⊆ U) (hS : ∑ i ∈ S, (D.tile i).localAngle x = Θ - α) :
    ∀ G ∈ U, G ∉ S → (D.tile G).localAngle x ≠ 0 → (D.tile G).localAngle x = α := by
  have hpi := Real.pi_pos
  set T : Finset (Fin N) := U \ S with hT
  have hTsum : ∑ i ∈ T, (D.tile i).localAngle x = α := by
    have := Finset.sum_sdiff hSU (f := fun i => (D.tile i).localAngle x)
    linarith
  have hnn : ∀ i, 0 ≤ (D.tile i).localAngle x := fun i => (D.tile i).localAngle_nonneg x
  have hle : ∀ i ∈ T, (D.tile i).localAngle x ≤ α := by
    intro i hi
    have := Finset.single_le_sum (fun m _ => hnn m) hi
    linarith
  have hcases : ∀ i ∈ T, (D.tile i).localAngle x = 0 ∨ (D.tile i).localAngle x = α ∨
      (D.tile i).localAngle x = β ∨ (D.tile i).localAngle x = γ := by
    intro i hi
    exact local_cases D model hcong hA0 hA1 hA2 x i (by have := hle i hi; linarith [show α < Real.pi by linarith])
  intro G hGU hG hne
  have hGT : G ∈ T := Finset.mem_sdiff.mpr ⟨hGU, hG⟩
  have hrest : ∑ i ∈ T.erase G, (D.tile i).localAngle x = α - (D.tile G).localAngle x := by
    have := Finset.add_sum_erase T (fun i => (D.tile i).localAngle x) hGT
    beta_reduce at this
    linarith
  obtain ⟨X, Y, Z, hXYZ⟩ := Erdos634.PinPlumbing.sum_of_values_real (T.erase G) (fun i => (D.tile i).localAngle x)
    α β γ (fun i hi => hcases i (Finset.mem_of_mem_erase hi))
  rw [hrest] at hXYZ
  rcases hcases G hGT with h0 | hαv | hβv | hγv
  · exact absurd h0 hne
  · exact hαv
  · exfalso
    rw [hβv] at hXYZ
    have := (atoms_sector h3 hγ H1 X (Y + 1) Z).1 (by push_cast; linarith)
    omega
  · exfalso
    rw [hγv] at hXYZ
    have := (atoms_sector h3 hγ H1 X Y (Z + 1)).1 (by push_cast; linarith)
    omega

end Erdos634.Draft.BRPFW4

#print axioms Erdos634.Draft.BRPFW4.pinfan_wallB
#print axioms Erdos634.Draft.BRPFW4.residue_alpha_inB
