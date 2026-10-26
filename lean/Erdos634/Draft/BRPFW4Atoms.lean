import Mathlib
import Erdos634.Draft.BRPFW4Def
import Erdos634.Draft.BeesonRowSect10
import Erdos634.Draft.FluxGridWitness

/-!
# BRPF W4, session S1 (module C1): angle atoms of the paper's tile used by Lemmas 32-34

NOTE, UNAUDITED.  Credit: Michael Beeson and Rosu (Lemma 23, Lemma 25, Lemmas 32-34), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.  Formalization debt.

With `3 alpha + 2 beta = pi`, `alpha not in Q pi`, `gamma = 2 alpha + beta`: the sector atoms the printed proofs use (a sector of angle `alpha`, `beta`, `alpha + beta`, `alpha + 2 beta = pi - 2 alpha`
is filled by exactly the listed tiles), the numerical facts `pi - beta - gamma = alpha`, `pi - alpha - gamma = beta`, `pi - gamma = alpha + beta < gamma`, and "at most one gamma in a
half-plane" (`gamma > pi/2`).  Witness: the 44-tiling angles `alpha44, beta44`.
-/

namespace Erdos634.Draft.BRPFW4

open Real

section atoms

variable {α β γ : ℝ}

theorem gamma_def (h3 : 3 * α + 2 * β = π) (hγ : γ = 2 * α + β) : α + β + γ = π := by linarith

theorem pi_sub_beta_gamma (h3 : 3 * α + 2 * β = π) (hγ : γ = 2 * α + β) : π - β - γ = α := by linarith
theorem pi_sub_alpha_gamma (h3 : 3 * α + 2 * β = π) (hγ : γ = 2 * α + β) : π - α - γ = β := by linarith
theorem pi_sub_gamma (h3 : 3 * α + 2 * β = π) (hγ : γ = 2 * α + β) : π - γ = α + β := by linarith
theorem pi_sub_two_alpha (h3 : 3 * α + 2 * β = π) : π - 2 * α = α + 2 * β := by linarith

theorem gamma_gt_half (h3 : 3 * α + 2 * β = π) (hγ : γ = 2 * α + β) (hα : 0 < α) : π / 2 < γ := by linarith

theorem alpha_beta_lt_gamma (h3 : 3 * α + 2 * β = π) (hγ : γ = 2 * α + β) (hα : 0 < α) : α + β < γ := by
  rw [hγ]; linarith

/-- at most one `gamma` among the angles of a straight angle / half-plane -/
theorem one_gamma (h3 : 3 * α + 2 * β = π) (hγ : γ = 2 * α + β) (hα : 0 < α) (hβ : 0 < β) {z : ℕ}
    {y x : ℕ} (h : (x : ℝ) * α + y * β + z * γ ≤ π) : z ≤ 1 := by
  by_contra hz
  push_neg at hz
  have h2 : (2 : ℝ) ≤ z := by exact_mod_cast hz
  have hx : (0 : ℝ) ≤ x := Nat.cast_nonneg _
  have hy : (0 : ℝ) ≤ y := Nat.cast_nonneg _
  have : (z : ℝ) * γ ≥ 2 * γ := by nlinarith [show 0 < γ by rw [hγ]; linarith]
  nlinarith [mul_nonneg hx hα.le, mul_nonneg hy hβ.le]

end atoms

/-- the sector atoms (Lemma 23), repackaged with the tile's `gamma` -/
theorem atoms_sector {α β γ : ℝ} (h3 : 3 * α + 2 * β = π) (hγ : γ = 2 * α + β) (H1 : ¬ ∃ r : ℚ, α = (r : ℝ) * π)
    (x y z : ℕ) :
    ((x : ℝ) * α + y * β + z * γ = α → x = 1 ∧ y = 0 ∧ z = 0) ∧
    ((x : ℝ) * α + y * β + z * γ = β → x = 0 ∧ y = 1 ∧ z = 0) ∧
    ((x : ℝ) * α + y * β + z * γ = α + β → x = 1 ∧ y = 1 ∧ z = 0) ∧
    ((x : ℝ) * α + y * β + z * γ = α + 2 * β → x = 1 ∧ y = 2 ∧ z = 0) := by
  subst hγ
  obtain ⟨a1, a2, a3, -, a5⟩ := Erdos634.BeesonRow.lemma23_items α β h3 H1 x y z
  exact ⟨a1, a2, a3, a5⟩

/-- witness: the 44-tiling's angles satisfy every hypothesis of the atoms (and the figure facts) -/
theorem atoms_witness :
    3 * Erdos634.Draft.FluxGridWitness.α44 + 2 * Erdos634.Draft.FluxGridWitness.β44 = π ∧
    (¬ ∃ r : ℚ, Erdos634.Draft.FluxGridWitness.α44 = (r : ℝ) * π) ∧
    (∀ x y z : ℕ, (x : ℝ) * Erdos634.Draft.FluxGridWitness.α44 + y * Erdos634.Draft.FluxGridWitness.β44 +
        z * (2 * Erdos634.Draft.FluxGridWitness.α44 + Erdos634.Draft.FluxGridWitness.β44) =
        Erdos634.Draft.FluxGridWitness.α44 → x = 1 ∧ y = 0 ∧ z = 0) := by
  have h3 := Erdos634.Draft.FluxGridWitness.three_α_two_β
  have h1 := Erdos634.Draft.FluxGridWitness.α44_irr
  refine ⟨h3, h1, fun x y z h => ?_⟩
  exact (atoms_sector h3 rfl h1 x y z).1 h

end Erdos634.Draft.BRPFW4

#print axioms Erdos634.Draft.BRPFW4.atoms_sector
#print axioms Erdos634.Draft.BRPFW4.one_gamma
#print axioms Erdos634.Draft.BRPFW4.atoms_witness
