import Mathlib
import Erdos634.Draft.BeesonMap34b
import Erdos634.Draft.BeesonFan3L74
import Erdos634.Draft.BeesonMap24c
import Erdos634.Draft.FluxGRow3RPAnyLabel
import Erdos634.Draft.FluxDRow4AnyLabel
import Erdos634.Draft.LaczFormalL6Wit1
import Erdos634.Draft.A1FieldClause
import Erdos634.Realizable

/-!
# Beeson 1206.1974 v7, Theorem 7.8 (I-T7.8): normal form of a right tile on an isosceles target (batch 36b)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemmas 7.4-7.7, Theorem 7.8), Beeson-Rosu, Laczkovich, Zhang, Paliy.
Formalization debt, not progress on the /goal outcomes.

`normal_form`: a real `CongruentDissection` with tile angles `(alpha, beta, pi/2)` and an isosceles target `(beta, beta, 2 alpha)` is
replaced (relabel + scale) by one in the position of `BeesonFan3.l74_full`: model `m0 = beta`, `m1 = pi/2`, `m2 = alpha`, `c = 1`
(`sideLen D' 2 = 1`), target `A = t0`, `B = t1` (apex), `C = t2`, `|AB| = |BC|`, base angle at `A` = model angle `beta`.
-/

open scoped Classical

namespace Erdos634.BeesonMap36

open Erdos634.Geometry Erdos634.Draft.LaczFormal Erdos634.Draft.TheoremPConditional Erdos634.EdgeWordConversion
  Erdos634.Geometry.Row3.RP

/-- the cyclic relabelling `0 -> 1 -> 2 -> 0` -/
def cyc : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

theorem cyc_vals : cyc 0 = 1 ∧ cyc 1 = 2 ∧ cyc 2 = 0 := by decide

theorem normal_form {N : ℕ} (D : CongruentDissection N) {α β : ℝ} (ht : TileAngles D α β (Real.pi / 2))
    (hg : TgtAngles D β β (2 * α)) :
    ∃ D' : CongruentDissection N,
      sideLen D' 0 ^ 2 + sideLen D' 1 ^ 2 = sideLen D' 2 ^ 2 ∧ sideLen D' 2 = 1 ∧
      dist (D'.target.pts 0) (D'.target.pts 1) = dist (D'.target.pts 1) (D'.target.pts 2) ∧
      D'.target.angleAt 0 = D'.model.angleAt 0 ∧
      D'.model.angleAt 0 = β ∧ D'.model.angleAt 1 = Real.pi / 2 ∧ D'.model.angleAt 2 = α ∧
      D'.target.angleAt 0 = β ∧ D'.target.angleAt 2 = β ∧ D'.target.angleAt 1 = 2 * α := by
  obtain ⟨ρ, r0, r1, r2⟩ := ht
  obtain ⟨κ, k0, k1, k2⟩ := hg
  obtain ⟨c1v, c2v, c3v⟩ := cyc_vals
  set τ : Equiv.Perm (Fin 3) := ρ * cyc with hτ
  set σ : Equiv.Perm (Fin 3) := κ * Equiv.swap 1 2 with hσ
  set D1 := (relabelModel D τ).relabelTarget' σ with hD1
  have m0 : D1.model.angleAt 0 = β := by
    rw [angleAt_of_pts (T := D.model) τ (fun k => rfl)]
    simpa [hτ, c1v] using r1
  have m1 : D1.model.angleAt 1 = Real.pi / 2 := by
    rw [angleAt_of_pts (T := D.model) τ (fun k => rfl)]
    simpa [hτ, c2v] using r2
  have m2 : D1.model.angleAt 2 = α := by
    rw [angleAt_of_pts (T := D.model) τ (fun k => rfl)]
    simpa [hτ, c3v] using r0
  have s12 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 ∧ (Equiv.swap (1 : Fin 3) 2) 1 = 2 ∧
      (Equiv.swap (1 : Fin 3) 2) 2 = 1 := by decide
  have t0 : D1.target.angleAt 0 = β := by
    rw [angleAt_of_pts (T := D.target) σ (fun k => rfl)]
    simpa [hσ, s12.1] using k0
  have t1 : D1.target.angleAt 1 = 2 * α := by
    rw [angleAt_of_pts (T := D.target) σ (fun k => rfl)]
    simpa [hσ, s12.2.1] using k2
  have t2 : D1.target.angleAt 2 = β := by
    rw [angleAt_of_pts (T := D.target) σ (fun k => rfl)]
    simpa [hσ, s12.2.2] using k1
  -- positive hypotenuse
  have hc0 : 0 < sideLen D1 2 := by
    have : sideLen D1 2 = dist (D1.model.pts 2) (D1.model.pts 0) := by
      show dist (D1.model.pts 2) (D1.model.pts (2 + 1)) = _
      rfl
    rw [this]
    exact dist_pos.mpr (fun h => by have := D1.model.indep.injective h; exact absurd this (by decide))
  set ν : ℝ := 1 / sideLen D1 2 with hν
  have hν0 : 0 < ν := by positivity
  set D' := Erdos634.Realizable.scaleDissection (D1.model.pts 0) ν hν0.ne' D1 with hD'
  have hmd : ∀ i j : Fin 3, dist (D'.model.pts i) (D'.model.pts j) = ν * dist (D1.model.pts i) (D1.model.pts j) := by
    intro i j
    rw [hD', Erdos634.Realizable.scaleDissection_model_pts, Erdos634.Realizable.scaleDissection_model_pts,
      Erdos634.Realizable.homothetyEquiv_dist, abs_of_pos hν0]
  have htd : ∀ i j : Fin 3, dist (D'.target.pts i) (D'.target.pts j) = ν * dist (D1.target.pts i) (D1.target.pts j) := by
    intro i j
    rw [hD', Erdos634.Realizable.scaleDissection_target_pts, Erdos634.Realizable.scaleDissection_target_pts,
      Erdos634.Realizable.homothetyEquiv_dist, abs_of_pos hν0]
  have hmo : ∀ j, D'.model.oppLen j = ν * D1.model.oppLen j := fun j => hmd _ _
  have hto : ∀ j, D'.target.oppLen j = ν * D1.target.oppLen j := fun j => htd _ _
  have ma := fun j => angleAt_of_scaled D1.model D'.model ν hν0 hmo j
  have ta := fun j => angleAt_of_scaled D1.target D'.target ν hν0 hto j
  -- Pythagoras on D1: right angle at m1, hypotenuse oppLen 1
  have hp0 : 0 < D1.model.oppLen 0 := D1.model.oppLen_pos 0
  have hp2 : 0 < D1.model.oppLen 2 := D1.model.oppLen_pos 2
  have hcos := Erdos634.Draft.G3CAng.cos_angleAt_opp D1.model 1 (by simpa using hp2) (by simpa using hp0)
  rw [m1, Real.cos_pi_div_two] at hcos
  have hpy : D1.model.oppLen 2 ^ 2 + D1.model.oppLen 0 ^ 2 = D1.model.oppLen 1 ^ 2 := by
    have hd : 2 * D1.model.oppLen (1 + 1) * D1.model.oppLen (1 + 2) ≠ 0 := by
      have : (1 : Fin 3) + 1 = 2 := rfl
      have h2 : (1 : Fin 3) + 2 = 0 := rfl
      rw [this, h2]; positivity
    have h := (div_eq_zero_iff.mp hcos.symm).resolve_right hd
    have e1 : (1 : Fin 3) + 1 = 2 := rfl
    have e2 : (1 : Fin 3) + 2 = 0 := rfl
    rw [e1, e2] at h
    linarith
  -- isosceles on D1: angles at 0 and 2 equal => opposite sides equal
  have hiso1 : D1.target.oppLen 2 = D1.target.oppLen 0 := by
    have hs := D1.target.lawSin 0 2
    have a0 : Real.sin (D1.target.angleAt 0) = Real.sin (D1.target.angleAt 2) := by rw [t0, t2]
    have hsp : 0 < Real.sin (D1.target.angleAt 0) :=
      Erdos634.Geometry.A1Field.sin_angle_pos D1.target 0
    rw [← a0] at hs
    have := mul_right_cancel₀ hsp.ne' (by linarith [hs] : D1.target.oppLen 0 * Real.sin (D1.target.angleAt 0) = D1.target.oppLen 2 * Real.sin (D1.target.angleAt 0))
    exact this.symm
  refine ⟨D', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- sides
    have e0 : sideLen D' 0 = D'.model.oppLen 2 := rfl
    have e1 : sideLen D' 1 = D'.model.oppLen 0 := rfl
    have e2 : sideLen D' 2 = D'.model.oppLen 1 := rfl
    rw [e0, e1, e2, hmo, hmo, hmo]
    have : ν ^ 2 * (D1.model.oppLen 2 ^ 2 + D1.model.oppLen 0 ^ 2) = ν ^ 2 * D1.model.oppLen 1 ^ 2 := by rw [hpy]
    nlinarith
  · have e2 : sideLen D' 2 = D'.model.oppLen 1 := rfl
    have e2' : sideLen D1 2 = D1.model.oppLen 1 := rfl
    rw [e2, hmo, ← e2', hν]
    field_simp
  · have e0 : dist (D'.target.pts 0) (D'.target.pts 1) = D'.target.oppLen 2 := rfl
    have e1 : dist (D'.target.pts 1) (D'.target.pts 2) = D'.target.oppLen 0 := rfl
    rw [e0, e1, hto, hto, hiso1]
  · rw [ta 0, ma 0, t0, m0]
  · rw [ma 0, m0]
  · rw [ma 1, m1]
  · rw [ma 2, m2]
  · rw [ta 0, t0]
  · rw [ta 2, t2]
  · rw [ta 1, t1]

end Erdos634.BeesonMap36
