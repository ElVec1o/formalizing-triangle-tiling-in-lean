import Mathlib
import Erdos634.Draft.BRPFOwn4e
import Erdos634.Draft.ThmDStopBeta

/-!
# BRPFApex1: an alpha corner of a tile has its two edges of lengths b and c  (NOTE/UNAUDITED)
Credit: Michael Beeson and Rosu (arXiv 2607.23453 v3, Theorem 37 proof, apex fan), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
For a congruent dissection with model sides `(km, k^2 - m^2, k^2)`, a tile whose angle at a vertex is `alpha` has the two edges at that vertex of lengths `k^2 - m^2` and `k^2` (in either order).
-/

open scoped Classical
open Erdos634.Geometry Erdos634.Draft.ThmDRun

namespace Erdos634.Draft.BRPFW4

variable {N : ℕ}

theorem alpha_edges (D₀ : CongruentDissection N) (m k : ℕ) (hm : 1 ≤ m) (hmk : m < k)
    (hMod : Erdos634.Draft.FDBBaseBetaE1.HasSides D₀.model ((m : ℝ) * k) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((k : ℝ) ^ 2))
    (i : Fin N) {k0 m0 j0 : Fin 3} (hkm : k0 ≠ m0) (hkj : k0 ≠ j0) (hmj : m0 ≠ j0)
    (h : (D₀.tile i).localAngle ((D₀.tile i).pts k0) = alphaT m k) :
    (dist ((D₀.tile i).pts k0) ((D₀.tile i).pts m0) = (k : ℝ) ^ 2 - (m : ℝ) ^ 2 ∧
        dist ((D₀.tile i).pts k0) ((D₀.tile i).pts j0) = (k : ℝ) ^ 2) ∨
    (dist ((D₀.tile i).pts k0) ((D₀.tile i).pts m0) = (k : ℝ) ^ 2 ∧
        dist ((D₀.tile i).pts k0) ((D₀.tile i).pts j0) = (k : ℝ) ^ 2 - (m : ℝ) ^ 2) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hmk' : (m : ℝ) < k := by exact_mod_cast hmk
  have hb : 0 < (k : ℝ) ^ 2 - (m : ℝ) ^ 2 := by nlinarith
  have hirr := alphaT_irr m k hm hmk
  have hαβ : alphaT m k ≠ betaT m k := by
    intro hh
    have hrel := rel_gen m k
    have : (5 : ℝ) * alphaT m k + (-1 : ℤ) * Real.pi = 0 := by push_cast; linarith
    have h5 := Erdos634.Geometry.angle_indep hirr 5 (-1) (by exact_mod_cast this)
    omega
  have hang : alphaT m k = EuclideanGeometry.angle ((D₀.tile i).pts m0) ((D₀.tile i).pts k0) ((D₀.tile i).pts j0) := by
    rw [← h]; exact localAngle_vertex3 _ hkm hkj hmj
  have hcosα := cos_alphaT_gen m k hm hmk
  have hcpos : 0 < Real.cos (alphaT m k) := by
    rw [hcosα]
    have : (m : ℝ) ^ 2 / (2 * (k : ℝ) ^ 2) < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith
    linarith
  obtain ⟨σ, hσ⟩ := (D₀.tiles_congruent i).dist_eq
  obtain ⟨τ, h1, h2, h3⟩ := hMod
  have d01 : dist (D₀.model.pts (τ 0)) (D₀.model.pts (τ 1)) = (k : ℝ) ^ 2 := h3
  have d10 : dist (D₀.model.pts (τ 1)) (D₀.model.pts (τ 0)) = (k : ℝ) ^ 2 := (dist_comm _ _).trans h3
  have d12 : dist (D₀.model.pts (τ 1)) (D₀.model.pts (τ 2)) = (m : ℝ) * k := h1
  have d21 : dist (D₀.model.pts (τ 2)) (D₀.model.pts (τ 1)) = (m : ℝ) * k := (dist_comm _ _).trans h1
  have d20 : dist (D₀.model.pts (τ 2)) (D₀.model.pts (τ 0)) = (k : ℝ) ^ 2 - (m : ℝ) ^ 2 := h2
  have d02 : dist (D₀.model.pts (τ 0)) (D₀.model.pts (τ 2)) = (k : ℝ) ^ 2 - (m : ℝ) ^ 2 := (dist_comm _ _).trans h2
  have e1 := hσ k0 m0
  have e2 := hσ k0 j0
  have e3 := hσ m0 j0
  have hsk := σ.injective.ne hkm
  have hsj := σ.injective.ne hkj
  have hsm := σ.injective.ne hmj
  obtain ⟨x, hx⟩ : ∃ x : Fin 3, τ x = σ k0 := ⟨τ.symm (σ k0), by simp⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin 3, τ y = σ m0 := ⟨τ.symm (σ m0), by simp⟩
  obtain ⟨z, hz⟩ : ∃ z : Fin 3, τ z = σ j0 := ⟨τ.symm (σ j0), by simp⟩
  rw [← hx, ← hy] at e1 hsk
  rw [← hx, ← hz] at e2 hsj
  rw [← hy, ← hz] at e3 hsm
  have hxy : x ≠ y := fun hh => hsk (by rw [hh])
  have hxz : x ≠ z := fun hh => hsj (by rw [hh])
  have hyz : y ≠ z := fun hh => hsm (by rw [hh])
  have key : ∀ x y z : Fin 3, x ≠ y → x ≠ z → y ≠ z →
      (x = 0 ∧ y = 1 ∧ z = 2) ∨ (x = 0 ∧ y = 2 ∧ z = 1) ∨ (x = 1 ∧ y = 0 ∧ z = 2) ∨
      (x = 1 ∧ y = 2 ∧ z = 0) ∨ (x = 2 ∧ y = 0 ∧ z = 1) ∨ (x = 2 ∧ y = 1 ∧ z = 0) := by decide
  have hlaw := EuclideanGeometry.law_cos ((D₀.tile i).pts m0) ((D₀.tile i).pts k0) ((D₀.tile i).pts j0)
  rw [← hang, hcosα] at hlaw
  rw [dist_comm ((D₀.tile i).pts m0) ((D₀.tile i).pts k0), dist_comm ((D₀.tile i).pts j0) ((D₀.tile i).pts k0)] at hlaw
  set C : ℝ := 1 - (m : ℝ) ^ 2 / (2 * (k : ℝ) ^ 2) with hCd
  have hC : C * (2 * (k : ℝ) ^ 2) = 2 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2 := by
    rw [hCd]; field_simp
  have hCpos : 0 < C := by rw [← hcosα]; exact hcpos
  have hcb : ∀ (c1 c2 c3 : ℝ), c3 * c3 = c1 * c1 + c2 * c2 - 2 * c1 * c2 * C →
      ((c1 = (k : ℝ) ^ 2 ∧ c2 = (m : ℝ) * k ∧ c3 = (k : ℝ) ^ 2 - (m : ℝ) ^ 2) ∨
        (c1 = (m : ℝ) * k ∧ c2 = (k : ℝ) ^ 2 ∧ c3 = (k : ℝ) ^ 2 - (m : ℝ) ^ 2)) → False := by
    intro c1 c2 c3 hl hc
    have hpoly : (m : ℝ) * (2 * (k : ℝ) ^ 3 - 3 * (k : ℝ) ^ 2 * m - k * (m : ℝ) ^ 2 + (m : ℝ) ^ 3) = 0 := by
      rcases hc with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;> subst a1 <;> subst a2 <;> subst a3 <;>
        linear_combination hl - ((k : ℝ) * m) * hC
    have hp2 : 2 * (k : ℝ) ^ 3 - 3 * (k : ℝ) ^ 2 * m - k * (m : ℝ) ^ 2 + (m : ℝ) ^ 3 = 0 := by
      rcases mul_eq_zero.mp hpoly with h0 | h0
      · exact absurd h0 hm0.ne'
      · exact h0
    have hk2 : (0 : ℝ) < 2 * (k : ℝ) ^ 3 := by positivity
    have : Real.cos (alphaT m k) = Real.cos (betaT m k) := by
      rw [hcosα, cos_betaT_gen m k hm hmk]
      rw [eq_div_iff hk2.ne']
      have hk1 : (k : ℝ) ≠ 0 := hk.ne'
      have : C * (2 * (k : ℝ) ^ 2) * k = (2 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2) * k := by rw [hC]
      linear_combination this + hp2
    exact hαβ (Real.injOn_cos (alphaT_mem_gen m k hm hmk) (betaT_mem_gen m k) this)
  have hcg : ∀ (c1 c2 c3 : ℝ), c3 * c3 = c1 * c1 + c2 * c2 - 2 * c1 * c2 * C →
      ((c1 = (m : ℝ) * k ∧ c2 = (k : ℝ) ^ 2 - (m : ℝ) ^ 2 ∧ c3 = (k : ℝ) ^ 2) ∨
        (c1 = (k : ℝ) ^ 2 - (m : ℝ) ^ 2 ∧ c2 = (m : ℝ) * k ∧ c3 = (k : ℝ) ^ 2)) → False := by
    intro c1 c2 c3 hl hc
    have hpos : 0 < (m : ℝ) * ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) * ((m : ℝ) + 2 * k * C) := by positivity
    rcases hc with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;> subst a1 <;> subst a2 <;> subst a3 <;>
      · have : (m : ℝ) * ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) * ((m : ℝ) + 2 * k * C) = 0 := by linear_combination hl
        linarith
  rcases key x y z hxy hxz hyz with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rw [e1, e2, d01, d02]; right; exact ⟨rfl, rfl⟩
  · rw [e1, e2, d02, d01]; left; exact ⟨rfl, rfl⟩
  · exfalso; rw [e1, e2, e3, d10, d12, d02] at hlaw
    exact hcb _ _ _ hlaw (Or.inl ⟨rfl, rfl, rfl⟩)
  · exfalso; rw [e1, e2, e3, d12, d10, d20] at hlaw
    exact hcb _ _ _ hlaw (Or.inr ⟨rfl, rfl, rfl⟩)
  · exfalso; rw [e1, e2, e3, d20, d21, d01] at hlaw
    exact hcg _ _ _ hlaw (Or.inr ⟨rfl, rfl, rfl⟩)
  · exfalso; rw [e1, e2, e3, d21, d20, d10] at hlaw
    exact hcg _ _ _ hlaw (Or.inl ⟨rfl, rfl, rfl⟩)

end Erdos634.Draft.BRPFW4

#print axioms Erdos634.Draft.BRPFW4.alpha_edges
