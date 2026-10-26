import Mathlib
import Erdos634.Draft.B633NB
import Erdos634.Draft.BeesonOther633E
import Erdos634.CornerAnglePerm
import Erdos634.Draft.FluxCRow5SideBridge

/-!
# B633N batch C: infrastructure for the non-square half of Section 5 of Erdos 633, and Prop 31 (2) for EVERY real dissection

NOTE, UNAUDITED.  Credit: Michael Beeson, Miklos Laczkovich, Yan X. Zhang (2604.03609, Prop 10, Prop 31); Laczkovich (DM 140 Thm 2.5);
Beeson-Rosu, Roșu, Paliy, Herdt.  Formalization debt, not progress on the /goal outcomes.

* `retarget`, `congr_angle_perm`, `std_form`: relabel a `CongruentDissection` so that tile and target angles appear in a prescribed order.
* `N_area`: the area relation in circumdiameter form, `N D_m^2 P_m = D_T^2 P_T` (`P` = product of the three sines).
* `target_side_rat`: if the tile's sides are pairwise commensurable then every side of the target is a rational multiple of any tile side
  (Lean: from `EdgeWordConversion.side_walk_congruent`, the unconditional "side = sum of tile edges").
* `prop31_unc`: **Prop 31 (2) for every real dissection**: tile `(alpha, pi/3 - alpha, 2 pi/3)`, target `(2 alpha, 2 beta, pi/3)`,
  `sqrt 3 tan(alpha/2)` rational => `N` is not a square.  This removes the hypothesis `hm` (rationality of `D_T / D_t`) that
  `BeesonOther633E.prop31_not_square_dissection` took.
-/

open Real Erdos634.Geometry
open Erdos634.Draft.BeesonOther633A Erdos634.Draft.BeesonOther633E Erdos634.Draft.BeesonOther633I Erdos634.Geometry.A1Field

namespace Erdos634.Draft.B633NC

variable {N : ℕ}

/-- Replace the target by a triangle with the same carrier. -/
noncomputable def retarget (D : CongruentDissection N) (T : Erdos634.Geometry.Tri) (h : D.target.carrier = T.carrier) : CongruentDissection N where
  toDissection := { target := T, tile := D.tile, covers := D.covers.trans h, interiors_disjoint := D.interiors_disjoint }
  model := D.model
  tiles_congruent := D.tiles_congruent

theorem retarget_target (D : CongruentDissection N) (T : Erdos634.Geometry.Tri) (h : D.target.carrier = T.carrier) :
    (retarget D T h).target = T := rfl

theorem retarget_model (D : CongruentDissection N) (T : Erdos634.Geometry.Tri) (h : D.target.carrier = T.carrier) :
    (retarget D T h).model = D.model := rfl

/-- Congruent triangles have the same angles up to a permutation. -/
theorem congr_angle_perm {T U : Erdos634.Geometry.Tri} (h : T.Congruent U) :
    [T.angleAt 0, T.angleAt 1, T.angleAt 2].Perm [U.angleAt 0, U.angleAt 1, U.angleAt 2] := by
  obtain ⟨σ, hσ⟩ := h.cornerAngle_perm
  have : ∀ k, T.angleAt k = U.angleAt (σ k) := fun k => (hσ k).symm
  have h3 := perm_reindex U.angleAt σ
  rw [← this 0, ← this 1, ← this 2] at h3
  exact h3

theorem relabel_model_ang (D : CongruentDissection N) (τ : Equiv.Perm (Fin 3)) (k : Fin 3) :
    (D.relabelModel τ).model.angleAt k = D.model.angleAt (τ k) := by
  have : D.model.relabel τ = Erdos634.NormalPosition.relabelTri D.model τ := Erdos634.NormalPosition.tri_eq_of_pts rfl
  show (D.model.relabel τ).angleAt k = _
  rw [this]; exact Erdos634.BADL2.relabel_ang D.model τ k

/-- Relabel model and target of a congruent dissection so that their angles appear in the prescribed orders. -/
theorem std_form (D : CongruentDissection N) {x y z p q r : ℝ}
    (hm : [x, y, z].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2])
    (ht : [p, q, r].Perm [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2]) :
    ∃ D' : CongruentDissection N, D'.model.angleAt 0 = x ∧ D'.model.angleAt 1 = y ∧ D'.model.angleAt 2 = z ∧
      D'.target.angleAt 0 = p ∧ D'.target.angleAt 1 = q ∧ D'.target.angleAt 2 = r := by
  obtain ⟨σ, hσ⟩ := perm_equiv (a := ![x, y, z]) (b := D.model.angleAt) (by simpa using hm)
  obtain ⟨τ, hτ⟩ := perm_equiv (a := ![p, q, r]) (b := D.target.angleAt) (by simpa using ht)
  refine ⟨Erdos634.BADL2.relabelCD (D.relabelModel σ) τ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := relabel_model_ang D σ 0; have h2 := hσ 0; simp at h2
    exact this.trans h2.symm
  · have := relabel_model_ang D σ 1; have h2 := hσ 1; simp at h2
    exact this.trans h2.symm
  · have := relabel_model_ang D σ 2; have h2 := hσ 2; simp at h2
    exact this.trans h2.symm
  · have := Erdos634.BADL2.relabel_ang D.target τ 0; have h2 := hτ 0; simp at h2
    exact this.trans h2.symm
  · have := Erdos634.BADL2.relabel_ang D.target τ 1; have h2 := hτ 1; simp at h2
    exact this.trans h2.symm
  · have := Erdos634.BADL2.relabel_ang D.target τ 2; have h2 := hτ 2; simp at h2
    exact this.trans h2.symm

/-- Product of the sines of the three angles. -/
noncomputable def Psin (T : Erdos634.Geometry.Tri) : ℝ := sin (T.angleAt 0) * sin (T.angleAt 1) * sin (T.angleAt 2)

theorem Psin_pos (T : Erdos634.Geometry.Tri) : 0 < Psin T := by
  unfold Psin
  exact mul_pos (mul_pos (sin_angle_pos T 0) (sin_angle_pos T 1)) (sin_angle_pos T 2)

/-- **Area relation in circumdiameter form.** -/
theorem N_area (D : CongruentDissection N) :
    (N : ℝ) * circD D.model ^ 2 * Psin D.model = circD D.target ^ 2 * Psin D.target := by
  have h := Erdos634.ARA.area_heron D
  rw [hh_circ, hh_circ] at h
  have hDm := circD_pos D.model
  have hDt := circD_pos D.target
  have hPm := Psin_pos D.model
  have hPt := Psin_pos D.target
  unfold Psin at hPm hPt ⊢
  have h2 : ((N : ℝ) * circD D.model ^ 2 * (sin (D.model.angleAt 0) * sin (D.model.angleAt 1) * sin (D.model.angleAt 2))) ^ 2
      = (circD D.target ^ 2 * (sin (D.target.angleAt 0) * sin (D.target.angleAt 1) * sin (D.target.angleAt 2))) ^ 2 := by
    nlinarith [h]
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  exact (sq_eq_sq₀ (by positivity) (by positivity)).1 h2

/-- If the model's sides are commensurable with its side `j0`, so are all sides of the target. -/
theorem target_side_rat (D : CongruentDissection N) (j0 : Fin 3)
    (hrat : ∀ j, ∃ q : ℚ, D.model.oppLen j = q * D.model.oppLen j0) (k : Fin 3) :
    ∃ q : ℚ, D.target.oppLen k = q * D.model.oppLen j0 := by
  obtain ⟨P, Q, R, hPQR, -⟩ := Erdos634.EdgeWordConversion.side_walk_congruent D (k + 1)
  obtain ⟨e0, e1, e2⟩ := Erdos634.Row5SideBridge.sideLen_eq_oppLen D
  rw [e0, e1, e2] at hPQR
  have hk : D.target.oppLen k = dist (D.target.pts (k + 1)) (D.target.pts (k + 1 + 1)) := by
    unfold Tri.oppLen
    have : k + 1 + 1 = k + 2 := by fin_cases k <;> rfl
    rw [this]
  rw [hk, ← hPQR]
  obtain ⟨q0, h0⟩ := hrat 0
  obtain ⟨q1, h1⟩ := hrat 1
  obtain ⟨q2, h2⟩ := hrat 2
  exact ⟨P * q2 + Q * q0 + R * q1, by rw [h0, h1, h2]; push_cast; ring⟩

/-- The circumdiameter ratio from one side ratio and equal opposite sines. -/
theorem circ_ratio (D : CongruentDissection N) (k j : Fin 3) (q : ℝ)
    (hq : D.target.oppLen k = q * D.model.oppLen j)
    (hs : sin (D.target.angleAt k) = sin (D.model.angleAt j)) :
    circD D.target / circD D.model = q := by
  have e1 := oppLen_eq D.target k
  have e2 := oppLen_eq D.model j
  have hs0 := sin_angle_pos D.model j
  have hDm := circD_pos D.model
  rw [e1, e2, hs] at hq
  have : circD D.target * sin (D.model.angleAt j) = q * (circD D.model * sin (D.model.angleAt j)) := hq
  rw [div_eq_iff hDm.ne']
  have := mul_right_cancel₀ hs0.ne' (by linarith [this] : circD D.target * sin (D.model.angleAt j) = (q * circD D.model) * sin (D.model.angleAt j))
  linarith

/-- Rationality of the model sides from rationality of the sine ratios. -/
theorem model_sides_rat (D : CongruentDissection N) (j0 : Fin 3)
    (hc : ∀ j, ∃ q : ℚ, (q : ℝ) = sin (D.model.angleAt j) / sin (D.model.angleAt j0)) :
    ∀ j, ∃ q : ℚ, D.model.oppLen j = q * D.model.oppLen j0 := by
  intro j
  obtain ⟨q, hq⟩ := hc j
  refine ⟨q, ?_⟩
  rw [oppLen_eq D.model j, oppLen_eq D.model j0, hq]
  have := (sin_angle_pos D.model j0).ne'
  field_simp

/-- **Prop 31 (2), every real dissection.**  Tile `(alpha, pi/3 - alpha, 2 pi/3)` at vertices `0, 1, 2`, target `(2 alpha, 2 beta, pi/3)`. -/
theorem prop31_unc (D : CongruentDissection N) {α : ℝ} (hα : 0 < α) (h1 : α < π / 3) (hr : Cond2 α)
    (m0 : D.model.angleAt 0 = α) (m1 : D.model.angleAt 1 = π / 3 - α) (m2 : D.model.angleAt 2 = 2 * π / 3)
    (t0 : D.target.angleAt 0 = 2 * α) (t1 : D.target.angleAt 1 = 2 * (π / 3 - α)) (t2 : D.target.angleAt 2 = π / 3) :
    ¬ IsSquare N := by
  have hpi := pi_pos
  -- commensurable tile
  have hcomm : Comm α (π / 3 - α) := (prop10_comm_iff (Or.inl (by ring))).2 ((prop10_cond_iff hα (by linarith)).2 hr)
  have hg : π - α - (π / 3 - α) = 2 * π / 3 := by ring
  obtain ⟨⟨qa, hqa⟩, ⟨qb, hqb⟩⟩ := hcomm
  rw [hg] at hqa hqb
  have hc : ∀ j, ∃ q : ℚ, (q : ℝ) = sin (D.model.angleAt j) / sin (D.model.angleAt 2) := by
    intro j
    fin_cases j
    · exact ⟨qa, by rw [hqa]; show _ = sin (D.model.angleAt 0) / _; rw [m0, m2]⟩
    · exact ⟨qb, by rw [hqb]; show _ = sin (D.model.angleAt 1) / _; rw [m1, m2]⟩
    · exact ⟨1, by have := (sin_angle_pos D.model 2).ne'; simp [this]⟩
  have hsides := model_sides_rat D 2 hc
  obtain ⟨q, hq⟩ := target_side_rat D 2 hsides 2
  have hs : sin (D.target.angleAt 2) = sin (D.model.angleAt 2) := by
    rw [t2, m2, show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub]
  have hm : circD D.target / circD D.model = q := circ_ratio D 2 2 q hq hs
  exact prop31_not_square_dissection D hα h1 hr m0 m1 m2 t0 t1 t2 ⟨q, hm.symm⟩

#print axioms std_form
#print axioms N_area
#print axioms target_side_rat
#print axioms prop31_unc

end Erdos634.Draft.B633NC
