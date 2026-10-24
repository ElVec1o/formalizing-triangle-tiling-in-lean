import Mathlib
import Erdos634.Draft.BeesonCol6Phi

/-!
# Beeson-Zhang (arXiv 2604.01314v1), Lemma 4.3: `Φ(θ + ψ) = Φ(θ) Φ(ψ)`

NOTE, UNAUDITED.  Credit: Beeson-Zhang (arXiv 2604.01314v1, Sect. 4.2, Lemma 4.3; Φ introduced by Laczkovich, DCG 48 (2012) p. 351, 365),
Beeson-Rosu, Paliy.  Formalization debt, not progress on the /goal outcomes.  Arithmetic only, no tiling.

`A = {j π/3 + k α : j, k ∈ ℤ}`, `Φ(j π/3 + k α) = (-1)^j` (printed Definition).  With `α` not a rational multiple of `π` the pair `(j,k)`
is unique (`repr_unique`), so `Phi` (defined by choice on `A`) is well defined (`phi_eq`).  `phi_mul` is the printed lemma, plus
closure `A + A ⊆ A`.  Print note: the printed uniqueness (`j ∈ {0..5}`) is a statement mod `2π`; here `j ∈ ℤ` is unique as a real.
-/

namespace Erdos634.Draft.BeesonMap18b

open Erdos634.BeesonCol6

/-- `A`: the set of angles `j π/3 + k α`. -/
def InA (α θ : ℝ) : Prop := ∃ j k : ℤ, θ = j * (Real.pi / 3) + k * α

theorem repr_unique {α : ℝ} (hα : ¬ ∃ q : ℚ, α = (q : ℝ) * Real.pi) {j k j' k' : ℤ}
    (h : (j : ℝ) * (Real.pi / 3) + k * α = j' * (Real.pi / 3) + k' * α) : j = j' ∧ k = k' := by
  have hk : k = k' := by
    by_contra hne
    apply hα
    have hne' : ((k : ℝ) - k') ≠ 0 := by
      intro h0; exact hne (by exact_mod_cast sub_eq_zero.mp h0)
    refine ⟨((j' : ℚ) - j) / (3 * ((k : ℚ) - k')), ?_⟩
    push_cast
    field_simp
    have : ((k : ℝ) - k') * α = ((j' : ℝ) - j) * (Real.pi / 3) := by linarith
    linarith
  subst hk
  refine ⟨?_, rfl⟩
  have : ((j : ℝ) - j') * (Real.pi / 3) = 0 := by linarith
  have hp : Real.pi / 3 ≠ 0 := by positivity
  have := (mul_eq_zero.mp this).resolve_right hp
  exact_mod_cast sub_eq_zero.mp this

/-- `Φ`, by choice on `A` (`0` off `A`). -/
noncomputable def Phi (α θ : ℝ) : ℤ := by
  classical
  exact if h : InA α θ then sg (Classical.choose h) else 0

theorem phi_eq {α : ℝ} (hα : ¬ ∃ q : ℚ, α = (q : ℝ) * Real.pi) (j k : ℤ) :
    Phi α ((j : ℝ) * (Real.pi / 3) + k * α) = sg j := by
  classical
  have h : InA α ((j : ℝ) * (Real.pi / 3) + k * α) := ⟨j, k, rfl⟩
  unfold Phi
  rw [dif_pos h]
  have hs := Classical.choose_spec h
  obtain ⟨k0, hk0⟩ := hs
  have := repr_unique hα (j := Classical.choose h) (k := k0) (j' := j) (k' := k) hk0.symm
  rw [this.1]

/-- **Beeson-Zhang Lemma 4.3.**  For `θ, ψ ∈ A`: `θ + ψ ∈ A` and `Φ(θ + ψ) = Φ(θ) Φ(ψ)`. -/
theorem phi_mul {α : ℝ} (hα : ¬ ∃ q : ℚ, α = (q : ℝ) * Real.pi) {θ ψ : ℝ} (hθ : InA α θ) (hψ : InA α ψ) :
    InA α (θ + ψ) ∧ Phi α (θ + ψ) = Phi α θ * Phi α ψ := by
  obtain ⟨j, k, rfl⟩ := hθ
  obtain ⟨p, q, rfl⟩ := hψ
  have e : ((j : ℝ) * (Real.pi / 3) + k * α) + ((p : ℝ) * (Real.pi / 3) + q * α)
      = ((j + p : ℤ) : ℝ) * (Real.pi / 3) + ((k + q : ℤ) : ℝ) * α := by push_cast; ring
  refine ⟨⟨j + p, k + q, e⟩, ?_⟩
  rw [e, phi_eq hα, phi_eq hα, phi_eq hα]
  unfold sg
  by_cases h1 : Even j <;> by_cases h2 : Even p <;> simp [h1, h2, Int.even_add]

/-- witness for the hypothesis (`α = 1`): `1 ∉ ℚ π`, and `π/3 + 1 ∈ A`, `Φ = -1`. -/
theorem wit : (¬ ∃ q : ℚ, (1 : ℝ) = (q : ℝ) * Real.pi) ∧ Phi 1 (((1:ℤ) : ℝ) * (Real.pi / 3) + ((1:ℤ) : ℝ) * 1) = -1 := by
  have h := Erdos634.BeesonCol6.phi_wit
  refine ⟨h.1, ?_⟩
  rw [phi_eq h.1]; decide

#print axioms phi_mul
end Erdos634.Draft.BeesonMap18b
