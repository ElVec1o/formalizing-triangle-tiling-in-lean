import Mathlib
import Erdos634.Draft.BRPFW4L34c5

/-!
Credit: Michael Beeson and Rosu (Lemma 34), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
# BRPF W4, Lemma 34 helper pieces c6: stops and end angles of the block in the original frame  (NOTE/UNAUDITED)
`chain_tile_data`: every tile of the typed chain, in the original frame: a `HasV` on `[P0 + x e, P0 + (x + len) e]` with the third vertex north, and its end angles.
`block_stopStart`, `block_stopEnd`, `block_ang1`, `block_ang2`.
-/

open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos634.Draft.BRPFW4

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.SideRun Set Erdos634.Draft.SideRunG Erdos634.MarchInduction
  Erdos634.MarchSlots Erdos634.BaseBetaTargetCoord Erdos634.Draft.W2E1 Erdos634.Draft.APrimeSeat1

variable {N : ℕ}

variable {D₀ D : CongruentDissection N} {g : Plane ≃ᵢ Plane} {m k : ℕ} {P0 e : Plane} {L ax ay : ℝ}
  {α β γ : ℝ} {mm : ℕ} {X : ℕ → ℝ} {tile : ℕ → Fin N} {τ : ℕ → Ty}

theorem chain_tile_data (S : SetupG D m k α β γ L ax ay)
    (hD : ∀ i m', (D.tile i).pts m' = g ((D₀.tile i).pts m'))
    (hgl : ∀ s : ℝ, g (P0 + s • e) = mkPt s 0) (hgc : ∀ z : Plane, (g (P0 + z)) 1 = cross e z)
    (Ch : ChainG D m k L mm X tile τ) {j : ℕ} (hj : j < mm) :
    (∃ W₀ : Plane, HasV D₀ (tile j) (P0 + X j • e) (P0 + (X j + (τ j).lenG (m : ℝ) (k : ℝ)) • e) W₀ ∧
        0 < cross e (W₀ - P0)) ∧
    (D₀.tile (tile j)).localAngle (P0 + X j • e) = angValB α β (tyOE (τ j)).l ∧
    (D₀.tile (tile j)).localAngle (P0 + (X j + (τ j).lenG (m : ℝ) (k : ℝ)) • e) = angValB α β (tyOE (τ j)).r := by
  obtain ⟨W, hW, hV⟩ := baseTile_hasV S (Ch.htile j hj)
  obtain ⟨W₀, hV0, hn⟩ := pull_axis hD hgl hgc hW hV
  have ang := baseTile_angles S (Ch.htile j hj)
  refine ⟨⟨W₀, hV0, hn⟩, ?_, ?_⟩
  · have := localAngle_hasV_transport g hD hV0
    rw [hgl] at this
    rw [← this]; exact ang.1
  · have := localAngle_hasV_transport g hD hV0.swap
    rw [hgl] at this
    rw [← this]; exact ang.2

section block

variable (S : SetupG D m k α β γ L ax ay)
  (hD : ∀ i m', (D.tile i).pts m' = g ((D₀.tile i).pts m'))
  (hgl : ∀ s : ℝ, g (P0 + s • e) = mkPt s 0) (hgc : ∀ z : Plane, (g (P0 + z)) 1 = cross e z)
  (Ch : ChainG D m k L mm X tile τ) {a h : ℕ}
  (hle : a + h ≤ mm) (hC : ∀ i, i < h → τ (a + i) = Ty.C1 ∨ τ (a + i) = Ty.C2)

include S hD hgl hgc Ch hle hC

theorem block_stopStart (hP0 : P0 ∈ Set.range D₀.target.pts) (hγ : γ = 2 * α + β)
    (hstart : a = 0 ∨ (0 < a ∧ (tyOE (τ (a - 1))).r = Ang.ga)) :
    StoppedAtStart D₀ γ (P0 + X a • e) e := by
  rcases hstart with h0 | ⟨ha, hga⟩
  · left
    subst h0
    rw [Ch.hX0, zero_smul, add_zero]; exact hP0
  · right
    have hj : a - 1 < mm := by omega
    obtain ⟨⟨W₀, hV0, -⟩, -, hr⟩ := chain_tile_data S hD hgl hgc Ch hj
    have hprev := Ch.prev ha (by omega)
    have hδ := Ty.lenG_pos S.e0 S.hef' (τ (a - 1))
    refine ⟨tile (a - 1), (τ (a - 1)).lenG (m : ℝ) (k : ℝ), W₀, hδ, ?_, ?_⟩
    · have := hV0.swap
      rw [hprev] at this
      have e1 : P0 + X (a - 1) • e = (P0 + X a • e) - ((τ (a - 1)).lenG (m : ℝ) (k : ℝ)) • e := by
        rw [← hprev]; module
      rw [e1] at this; exact this
    · rw [hprev] at hr
      rw [hr, hga, hγ]; rfl

theorem block_stopEnd (hP1 : P0 + L • e ∈ Set.range D₀.target.pts) (hγ : γ = 2 * α + β)
    (hend : a + h = mm ∨ (a + h < mm ∧ (tyOE (τ (a + h))).l = Ang.ga)) :
    StoppedAt D₀ γ ((P0 + X a • e) + ((h : ℝ) * (k : ℝ) ^ 2) • e) e := by
  have hX := block_X Ch hle hC h le_rfl
  have e0 : (P0 + X a • e) + ((h : ℝ) * (k : ℝ) ^ 2) • e = P0 + X (a + h) • e := by
    rw [hX]; module
  rw [e0]
  rcases hend with h0 | ⟨hlt, hga⟩
  · left
    rw [h0, Ch.hXm]; exact hP1
  · right
    obtain ⟨⟨W₀, hV0, -⟩, hl, -⟩ := chain_tile_data S hD hgl hgc Ch hlt
    have hδ := Ty.lenG_pos S.e0 S.hef' (τ (a + h))
    refine ⟨tile (a + h), (τ (a + h)).lenG (m : ℝ) (k : ℝ), W₀, hδ, ?_, ?_⟩
    · have e1 : P0 + (X (a + h) + (τ (a + h)).lenG (m : ℝ) (k : ℝ)) • e
          = (P0 + X (a + h) • e) + ((τ (a + h)).lenG (m : ℝ) (k : ℝ)) • e := by module
      rw [e1] at hV0; exact hV0
    · rw [hl, hga, hγ]; rfl

theorem block_ang1 (hh : 0 < h) :
    (D₀.tile (tile a)).localAngle (P0 + X a • e) = angValB α β (tyOE (τ a)).l := by
  have := (chain_tile_data S hD hgl hgc Ch (j := a) (by omega)).2.1
  exact this

theorem block_ang2 (hh : 0 < h) :
    (D₀.tile (tile (a + (h - 1)))).localAngle ((P0 + X a • e) + ((h : ℝ) * (k : ℝ) ^ 2) • e)
      = angValB α β (tyOE (τ (a + (h - 1)))).r := by
  have hX := block_X Ch hle hC
  have hj : a + (h - 1) < mm := by omega
  have h2 := (chain_tile_data S hD hgl hgc Ch hj).2.2
  have hc : (τ (a + (h - 1))).lenG (m : ℝ) (k : ℝ) = (k : ℝ) ^ 2 := by
    rcases hC (h - 1) (by omega) with h' | h' <;> rw [h'] <;> simp [Ty.lenG]
  rw [hc, hX (h - 1) (by omega)] at h2
  have e1 : P0 + (X a + ((h - 1 : ℕ) : ℝ) * (k : ℝ) ^ 2 + (k : ℝ) ^ 2) • e
      = (P0 + X a • e) + ((h : ℝ) * (k : ℝ) ^ 2) • e := by
    rw [Nat.cast_sub hh]; push_cast; module
  rw [e1] at h2; exact h2

end block

end Erdos634.Draft.BRPFW4
