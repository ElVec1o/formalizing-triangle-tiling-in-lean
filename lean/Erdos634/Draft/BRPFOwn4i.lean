import Mathlib
import Erdos634.Draft.BRPFOwn4h
import Erdos634.Draft.ThmDStopBeta

/-!
# BRPFOwn4i: the corner tile and the beta edges, for the printed Theorem 37 (NOTE/UNAUDITED)
Credit: Michael Beeson and Rosu (arXiv 2607.23453 v3, Lemma 23, Theorem 37 last paragraph), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
`model_angle_values2`: the model angles with the distances.  `beta_edges`: a tile vertex with local angle `beta` has its two edges of lengths `a = km` and `c = k^2` (in either order).
-/

open scoped Classical
open Erdos634.Geometry Erdos634.BaseBetaTargetCoord

namespace Erdos634.Draft.BRPFW4

variable {N : ℕ}

theorem model_angle_values2 (D₀ : CongruentDissection N) (m k : ℕ) (hm : 1 ≤ m) (hmk : m < k)
    (hMod : Erdos634.Draft.FDBBaseBetaE1.HasSides D₀.model ((m : ℝ) * k) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((k : ℝ) ^ 2)) :
    ∃ τ : Equiv.Perm (Fin 3), dist (D₀.model.pts (τ 1)) (D₀.model.pts (τ 2)) = (m : ℝ) * k ∧
      dist (D₀.model.pts (τ 2)) (D₀.model.pts (τ 0)) = (k : ℝ) ^ 2 - (m : ℝ) ^ 2 ∧
      dist (D₀.model.pts (τ 0)) (D₀.model.pts (τ 1)) = (k : ℝ) ^ 2 ∧ D₀.model.angleAt (τ 0) = alphaT m k ∧ D₀.model.angleAt (τ 1) = betaT m k ∧
      D₀.model.angleAt (τ 2) = 2 * alphaT m k + betaT m k := by
  obtain ⟨τ, h1, h2, h3⟩ := hMod
  have hk : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hmk' : (m : ℝ) < k := by exact_mod_cast hmk
  have hb : 0 < (k : ℝ) ^ 2 - (m : ℝ) ^ 2 := by nlinarith
  have n01 : τ 0 ≠ τ 1 := τ.injective.ne (by decide)
  have n02 : τ 0 ≠ τ 2 := τ.injective.ne (by decide)
  have n12 : τ 1 ≠ τ 2 := τ.injective.ne (by decide)
  have A0 : D₀.model.angleAt (τ 0) = alphaT m k := by
    rw [angleAt_eq_corner _ _ (τ 1) (τ 2) n01 n02 n12]
    have hc := cosAng_eq' (D₀.model.pts (τ 1)) (D₀.model.pts (τ 0)) (D₀.model.pts (τ 2)) ((k : ℝ) ^ 2) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2)
      ((m : ℝ) * k) (1 - (m : ℝ) ^ 2 / (2 * (k : ℝ) ^ 2)) ((dist_comm _ _).trans h3) h2 h1 (by positivity) hb
      (by field_simp; ring)
    exact Real.injOn_cos (cornerAngle_mem' _ _ _) (alphaT_mem_gen m k hm hmk) (hc.trans (cos_alphaT_gen m k hm hmk).symm)
  have A1 : D₀.model.angleAt (τ 1) = betaT m k := by
    rw [angleAt_eq_corner _ _ (τ 2) (τ 0) n12 n01.symm n02.symm]
    have hc := cosAng_eq' (D₀.model.pts (τ 2)) (D₀.model.pts (τ 1)) (D₀.model.pts (τ 0)) ((m : ℝ) * k) ((k : ℝ) ^ 2)
      ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((m : ℝ) * (3 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2) / (2 * (k : ℝ) ^ 3))
      ((dist_comm _ _).trans h1) h3 h2 (by positivity) (by positivity) (by field_simp; ring)
    exact Real.injOn_cos (cornerAngle_mem' _ _ _) (betaT_mem_gen m k) (hc.trans (cos_betaT_gen m k hm hmk).symm)
  refine ⟨τ, h1, h2, h3, A0, A1, ?_⟩
  have hs := Erdos634.Draft.LaczFormal.angleAt_sum D₀.model
  have hperm : ∀ f : Fin 3 → ℝ, f (τ 0) + f (τ 1) + f (τ 2) = f 0 + f 1 + f 2 := by
    intro f
    have := Equiv.sum_comp τ f
    simpa [Fin.sum_univ_three] using this
  have := hperm (fun j => D₀.model.angleAt j)
  simp only at this
  have hrel := rel_gen m k
  linarith



theorem beta_edges (D₀ : CongruentDissection N) (m k : ℕ) (hm : 1 ≤ m) (hmk : m < k)
    (hMod : Erdos634.Draft.FDBBaseBetaE1.HasSides D₀.model ((m : ℝ) * k) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((k : ℝ) ^ 2))
    (i : Fin N) {k0 m0 j0 : Fin 3} (hkm : k0 ≠ m0) (hkj : k0 ≠ j0) (hmj : m0 ≠ j0)
    (h : (D₀.tile i).localAngle ((D₀.tile i).pts k0) = betaT m k) :
    (dist ((D₀.tile i).pts k0) ((D₀.tile i).pts m0) = (m : ℝ) * k ∧
        dist ((D₀.tile i).pts k0) ((D₀.tile i).pts j0) = (k : ℝ) ^ 2) ∨
    (dist ((D₀.tile i).pts k0) ((D₀.tile i).pts m0) = (k : ℝ) ^ 2 ∧
        dist ((D₀.tile i).pts k0) ((D₀.tile i).pts j0) = (m : ℝ) * k) := by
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
  have hαpos := alphaT_pos_gen m k hm hmk
  obtain ⟨τ, d12, d20, d01, A0, A1, A2⟩ := model_angle_values2 D₀ m k hm hmk hMod
  obtain ⟨σ, hσ⟩ := (D₀.tiles_congruent i).dist_eq
  have n01 : τ 0 ≠ τ 1 := τ.injective.ne (by decide)
  have n02 : τ 0 ≠ τ 2 := τ.injective.ne (by decide)
  have n12 : τ 1 ≠ τ 2 := τ.injective.ne (by decide)
  have hsk := σ.injective.ne hkm
  have hsj := σ.injective.ne hkj
  have hsm := σ.injective.ne hmj
  have hang : betaT m k = cornerAngle (D₀.model.pts (σ m0)) (D₀.model.pts (σ k0)) (D₀.model.pts (σ j0)) := by
    rw [← h, Erdos634.Draft.ThmDRun.localAngle_vertex3 _ hkm hkj hmj]
    refine Erdos634.Geometry.angle_of_sss ?_ ?_ ?_ ?_ ?_
    · rw [dist_comm, hσ k0 m0, dist_comm]
    · rw [hσ k0 j0]
    · exact hσ m0 j0
    · exact fun hh => hkm ((D₀.tile i).indep.injective hh).symm
    · exact fun hh => hkj ((D₀.tile i).indep.injective hh).symm
  have hA : D₀.model.angleAt (σ k0) = betaT m k := by
    rw [angleAt_eq_corner _ _ (σ m0) (σ j0) hsk hsj hsm, ← hang]
  obtain ⟨x, hx⟩ : ∃ x : Fin 3, τ x = σ k0 := ⟨τ.symm (σ k0), by simp⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin 3, τ y = σ m0 := ⟨τ.symm (σ m0), by simp⟩
  obtain ⟨z, hz⟩ : ∃ z : Fin 3, τ z = σ j0 := ⟨τ.symm (σ j0), by simp⟩
  have hxy : x ≠ y := fun hh => hsk (by rw [← hx, ← hy, hh])
  have hxz : x ≠ z := fun hh => hsj (by rw [← hx, ← hz, hh])
  have hyz : y ≠ z := fun hh => hsm (by rw [← hy, ← hz, hh])
  have key : ∀ x y z : Fin 3, x ≠ y → x ≠ z → y ≠ z →
      (x = 0 ∧ y = 1 ∧ z = 2) ∨ (x = 0 ∧ y = 2 ∧ z = 1) ∨ (x = 1 ∧ y = 0 ∧ z = 2) ∨
      (x = 1 ∧ y = 2 ∧ z = 0) ∨ (x = 2 ∧ y = 0 ∧ z = 1) ∨ (x = 2 ∧ y = 1 ∧ z = 0) := by decide
  have e1 := hσ k0 m0
  have e2 := hσ k0 j0
  rw [← hx, ← hy] at e1
  rw [← hx, ← hz] at e2
  rw [← hx] at hA
  rcases key x y z hxy hxz hyz with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exfalso; rw [A0] at hA; exact hαβ hA
  · exfalso; rw [A0] at hA; exact hαβ hA
  · rw [e1, e2, (dist_comm _ _).trans d01, d12]; right; exact ⟨rfl, rfl⟩
  · rw [e1, e2, d12, (dist_comm _ _).trans d01]; left; exact ⟨rfl, rfl⟩
  · exfalso; rw [A2] at hA; linarith
  · exfalso; rw [A2] at hA; linarith

end Erdos634.Draft.BRPFW4
