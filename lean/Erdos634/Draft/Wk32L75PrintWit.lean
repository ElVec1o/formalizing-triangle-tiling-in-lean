import Mathlib
import Erdos634.Draft.Wk32L75Print
import Erdos634.Draft.BeesonL88C

/-!
# Wk32: witness for every hypothesis of the printed Lemma 7.5 (i) (`Wk32.l75_printed_i`)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v9 Lemma 7.5, Theorem 7.10), Beeson-Rosu, Laczkovich, Zhang, Paliy.

The 10-tiling of `ISO sqrt5 (2 sqrt5)` by the right triangle with legs 1, 2 (`BeesonL88B.witness_angles`) has tile angles `(alpha, beta, pi/2)`,
isosceles target `(beta, beta, 2 alpha)`, `alpha` an irrational multiple of `pi`; hence `beta = pi/2 - alpha` is not in `{pi/6, pi/4, pi/3}`,
and `sqrt (10/2) = sqrt 5` is irrational.  So all printed hypotheses hold and the conclusion is an instance of `l75_printed_i`.
-/

open scoped Classical

namespace Erdos634.Wk32

open Erdos634.Geometry Erdos634.Draft.LaczFormal Erdos634.Draft.TheoremPConditional

theorem tile_beta_eq {N : ℕ} {D : CongruentDissection N} {α β : ℝ} (ht : TileAngles D α β (Real.pi / 2)) :
    β = Real.pi / 2 - α := by
  obtain ⟨σ, h0, h1, h2⟩ := ht
  have hs : ∑ i : Fin 3, D.model.angleAt (σ i) = ∑ i : Fin 3, D.model.angleAt i :=
    Equiv.sum_comp σ (fun i => D.model.angleAt i)
  rw [Fin.sum_univ_three, Fin.sum_univ_three, h0, h1, h2] at hs
  have := angleAt_sum D.model
  linarith

/-- Every hypothesis of `l75_printed_i` holds on a real tiling, and the conclusion is exhibited on it (so the theorem is not vacuous). -/
theorem l75_printed_witness :
    ∃ (N : ℕ) (D : CongruentDissection N) (α β : ℝ), TileAngles D α β (Real.pi / 2) ∧ TgtAngles D β β (2 * α) ∧
      β ≠ Real.pi / 6 ∧ β ≠ Real.pi / 4 ∧ β ≠ Real.pi / 3 ∧ Irrational (Real.sqrt ((N : ℝ) / 2)) ∧
      ∃ (j k l : Fin 3) (x z : ℚ), D.model.angleAt j = α ∧ D.model.angleAt k = β ∧ D.model.angleAt l = Real.pi / 2 ∧
        D.model.oppLen j / D.model.oppLen l = x * Real.sqrt ((N : ℝ) / 2) ∧
        D.model.oppLen k / D.model.oppLen l = z * Real.sqrt ((N : ℝ) / 2) := by
  obtain ⟨D, α, β, ht, hg, hirr⟩ := Erdos634.Draft.BeesonL88.witness_angles
  have hβ := tile_beta_eq ht
  have hN : (Erdos634.Draft.BeesonL88.N10 : ℝ) / 2 = 5 := by norm_num [Erdos634.Draft.BeesonL88.N10]
  have hl : Irrational (Real.sqrt ((Erdos634.Draft.BeesonL88.N10 : ℝ) / 2)) := by
    rw [hN]
    have := Nat.Prime.irrational_sqrt (p := 5) (by norm_num)
    simpa using this
  have hne : ∀ q : ℚ, β = q * Real.pi → False := by
    intro q hq
    apply hirr
    refine ⟨1 / 2 - q, ?_⟩
    push_cast; rw [hβ] at hq; linarith
  have h6 : β ≠ Real.pi / 6 := fun h => hne (1 / 6) (by rw [h]; push_cast; ring)
  have h4 : β ≠ Real.pi / 4 := fun h => hne (1 / 4) (by rw [h]; push_cast; ring)
  have h3 : β ≠ Real.pi / 3 := fun h => hne (1 / 3) (by rw [h]; push_cast; ring)
  obtain ⟨σ, h0, h1, h2⟩ := ht
  obtain ⟨x, z, hx, hz⟩ := l75_printed_i D ⟨σ, h0, h1, h2⟩ hg h6 h4 h3 hl (σ 0) (σ 1) (σ 2) h0 h1 h2
  exact ⟨_, D, α, β, ⟨σ, h0, h1, h2⟩, hg, h6, h4, h3, hl, σ 0, σ 1, σ 2, x, z, h0, h1, h2, hx, hz⟩

end Erdos634.Wk32

#print axioms Erdos634.Wk32.tile_beta_eq
#print axioms Erdos634.Wk32.l75_printed_witness
