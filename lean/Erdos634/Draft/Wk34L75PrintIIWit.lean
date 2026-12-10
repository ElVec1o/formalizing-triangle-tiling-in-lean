import Mathlib
import Erdos634.Draft.Wk34L75PrintII
import Erdos634.Draft.Wk32L75PrintWit

/-!
# Wk34: witness for every hypothesis of the printed Lemma 7.5 (ii) (`Wk34.l75_printed_ii`)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v9 Lemma 7.5, Theorem 7.10), Beeson-Rosu, Laczkovich, Zhang, Paliy.
Formalization debt, not progress on the /goal outcomes.

The N = 10 tiling of `ISO sqrt5 (2 sqrt5)` by the right triangle with legs 1, 2 (`BeesonL88.witness_angles`): every hypothesis of `l75_printed_ii`
(tile angles, apex `v` with angle `2 alpha`, base angles `beta` at `v+1`, `v+2`, `beta` not in {pi/6, pi/4, pi/3}, `sqrt (N/2)` irrational,
right-angle vertex `l`) holds, and the conclusion is an instance of the theorem.
-/

open scoped Classical

namespace Erdos634.Wk34

open Erdos634.Geometry Erdos634.Draft.LaczFormal Erdos634.Draft.TheoremPConditional Erdos634.Draft.BeesonFan9

theorem l75_printed_ii_witness :
    ∃ (N : ℕ) (D : CongruentDissection N) (α β : ℝ) (v l : Fin 3), TileAngles D α β (Real.pi / 2) ∧
      D.target.angleAt v = 2 * α ∧ D.target.angleAt (v + 1) = β ∧ D.target.angleAt (v + 2) = β ∧
      β ≠ Real.pi / 6 ∧ β ≠ Real.pi / 4 ∧ β ≠ Real.pi / 3 ∧ Irrational (Real.sqrt ((N : ℝ) / 2)) ∧
      D.model.angleAt l = Real.pi / 2 ∧
      ((∀ e, OnSide D (v + 1) e → elen D e = D.model.oppLen l) ∧
       (∀ e, OnSide D v e → elen D e ≠ D.model.oppLen l) ∧
       (∀ e, OnSide D (v + 2) e → elen D e ≠ D.model.oppLen l)) := by
  obtain ⟨D, α, β, ht, hg, hirr⟩ := Erdos634.Draft.BeesonL88.witness_angles
  have hβ := Erdos634.Wk32.tile_beta_eq ht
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
  obtain ⟨κ, k0, k1, k2⟩ := hg
  have base : ∀ i : Fin 3, i ≠ κ 2 → D.target.angleAt i = β := by
    intro i hi
    obtain ⟨j, rfl⟩ := κ.surjective i
    have hf : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
    rcases hf j with rfl | rfl | rfl
    · exact k0
    · exact k1
    · exact absurd rfl hi
  have s1 : ∀ v : Fin 3, v + 1 ≠ v := by decide
  have s2 : ∀ v : Fin 3, v + 2 ≠ v := by decide
  have hconc := l75_printed_ii D ⟨σ, h0, h1, h2⟩ (κ 2) k2 (base _ (s1 _)) (base _ (s2 _)) h6 h4 h3 hl (σ 2) h2
  exact ⟨_, D, α, β, κ 2, σ 2, ⟨σ, h0, h1, h2⟩, k2, base _ (s1 _), base _ (s2 _), h6, h4, h3, hl, h2, hconc⟩

end Erdos634.Wk34

#print axioms Erdos634.Wk34.l75_printed_ii_witness
