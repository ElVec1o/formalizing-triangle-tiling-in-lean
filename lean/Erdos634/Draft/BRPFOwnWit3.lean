import Mathlib
import Erdos634.Draft.BRPFF
import Erdos634.Draft.G3HRows
import Erdos634.Draft.Row15JointWitness

/-!
# BRPFOwnWit3: hypothesis witnesses for the leaves `iso5`, `iso7`, `g1a` (Group 1 family, tile `(alpha, beta, 2 alpha + beta)` with `3 alpha + 2 beta = pi`)

NOTE, UNAUDITED.  Credit: Beeson and Rosu (arXiv 2607.23453, Table 3 and Theorem 16), Laczkovich, Bonfioli, Paliy.  Formalization debt (non-vacuity of the
own-route leaf hypotheses), not progress on the /goal outcomes.

For each leaf the four hypotheses `IrrPi alpha`, `3 alpha + 2 beta = pi`, `TileAngles D alpha beta (2 alpha + beta)`, and the printed `TgtAngles` shape hold jointly
for one REAL kernel-checked `CongruentDissection` of the corpus (tile `(2,3,4)` scaled, `alpha = FluxGridWitness.alpha44`, `beta = beta44`):
* `iso5` `(alpha, alpha, alpha + 2 beta)`: the 84-tiling (`R84TilingBridge`, via `G3CS3Control`);
* `iso7` `(alpha + beta, alpha + beta, alpha)`: the 48-tiling of the atom `A_4` (`G3CAtomTilingBridge`, via `G3CAtomControl`);
* `g1a` `(alpha, 2 alpha, 2 beta)`: the 77-tiling (`Tiling77Bridge`, via `Row15JointWitness`).
The leaf conclusions `Excl N` are trivial for these (composite `N`), so these are non-vacuity witnesses, not exclusions.
-/

open scoped Classical

namespace Erdos634.Draft.BRPFOwnWit3

open Erdos634.Geometry Erdos634.Draft.TheoremPConditional Erdos634.Draft.LaczFormal
open Erdos634.Draft.FluxGridWitness (α44 β44 α44_irr three_α_two_β)

/-! ### iso5 on the 84-tiling -/

theorem iso5_witness : ∃ (N : ℕ) (D : CongruentDissection N) (α β : ℝ), IrrPi α ∧ 3 * α + 2 * β = Real.pi ∧
    TileAngles D α β (2 * α + β) ∧ TgtAngles D α α (α + 2 * β) := by
  have hs := Erdos634.Draft.G3CS3Control.D.target.angleAt_sum
  have h2 : Erdos634.Draft.G3CS3Control.D.target.angleAt 2 = α44 + 2 * β44 := by
    rw [Erdos634.Draft.G3CS3Control.target_angle0, Erdos634.Draft.G3CS3Control.target_angle1] at hs
    linarith [three_α_two_β]
  obtain ⟨σ, h0, -, h1, -, h2', -⟩ := Erdos634.Draft.G3CS3Control.data
  exact ⟨_, Erdos634.Draft.G3CS3Control.D, α44, β44, α44_irr, three_α_two_β, ⟨σ, h0, h1, h2'⟩,
    ⟨1, by simpa using Erdos634.Draft.G3CS3Control.target_angle0, by simpa using Erdos634.Draft.G3CS3Control.target_angle1,
      by simpa using h2⟩⟩

/-! ### iso7 on the 48-tiling of the atom -/

theorem iso7_witness : ∃ (N : ℕ) (D : CongruentDissection N) (α β : ℝ), IrrPi α ∧ 3 * α + 2 * β = Real.pi ∧
    TileAngles D α β (2 * α + β) ∧ TgtAngles D (α + β) (α + β) α := by
  obtain ⟨σ, h0, -, h1, -, h2', -⟩ := Erdos634.Draft.G3CAtomControl.threeAlpha
  exact ⟨_, Erdos634.Draft.G3CAtomControl.D, α44, β44, α44_irr, three_α_two_β, ⟨σ, h0, h1, h2'⟩,
    Erdos634.Draft.G3CAtomControl.tgt_atom⟩

/-! ### g1a on the 77-tiling -/

open Erdos634.Draft.Row15JointWitness in
theorem g1a_witness : ∃ (N : ℕ) (D : CongruentDissection N) (α β : ℝ), IrrPi α ∧ 3 * α + 2 * β = Real.pi ∧
    TileAngles D α β (2 * α + β) ∧ TgtAngles D α (2 * α) (2 * β) := by
  have hs := D.model.angleAt_sum
  have hm1 : D.model.angleAt 1 = 2 * α44 + β44 := by
    rw [model_angle0, model_angle2] at hs
    linarith [three_α_two_β]
  have ht := D.target.angleAt_sum
  have h2 : D.target.angleAt 2 = 2 * β44 := by
    rw [target_angle0, target_angle1] at ht
    linarith [three_α_two_β]
  refine ⟨_, D, α44, β44, α44_irr, three_α_two_β, ⟨Equiv.swap 1 2, ?_, ?_, ?_⟩, ⟨Equiv.swap 0 1, ?_, ?_, ?_⟩⟩
  · rw [show (Equiv.swap (1 : Fin 3) 2) 0 = 0 by decide]; exact model_angle0
  · rw [show (Equiv.swap (1 : Fin 3) 2) 1 = 2 by decide]; exact model_angle2
  · rw [show (Equiv.swap (1 : Fin 3) 2) 2 = 1 by decide]; exact hm1
  · rw [show (Equiv.swap (0 : Fin 3) 1) 0 = 1 by decide]; exact target_angle1
  · rw [show (Equiv.swap (0 : Fin 3) 1) 1 = 0 by decide]; exact target_angle0
  · rw [show (Equiv.swap (0 : Fin 3) 1) 2 = 2 by decide]; exact h2

end Erdos634.Draft.BRPFOwnWit3
