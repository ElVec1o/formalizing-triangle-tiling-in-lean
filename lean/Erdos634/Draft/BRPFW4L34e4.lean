import Mathlib
import Erdos634.Draft.BRPFW4L34e3
import Erdos634.Draft.B633NC

/-!
Credit: Michael Beeson and Rosu (Lemma 34), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
# BRPF W4, Lemma 34 controls e4: `L34EndE` FAILS alone on a real side  (NOTE/UNAUDITED)
Dissection `D126s` (126-tiling scaled by 1/81, k = 3, m = 2), side `S = [V2, V0]` (the 9 `c` edges, `V2 = (17, 56 sqrt 2)`, direction `ec = (-17, -56 sqrt 2)/81`, length 81, target on the left):
every hypothesis of `PrintedL34` holds except `L34EndE`: the west end `V2` is a `beta` corner (the target angle there is `beta`, so no tile has its alpha angle at `V2`: `no_alpha_at_beta_corner` with the tile angles of the 126-tiling),
while at the east end `V0` tile 1 has its alpha angle and its `c` edge on `S` and no tile has an `a` or `c` edge on the ray along its `b` edge (that ray carries only `b` edges of tiles 0 and 1).  The conclusion holds here (the side is a run of 9 `c` edges), so this control shows
`L34EndE` is not vacuous in general (the lemma says nothing for this side).
-/

open scoped Classical
open Erdos634.Geometry Erdos634.CertCoord Erdos634.R126TilingBridge Erdos634.Z2Real Erdos634.Realizable
  Erdos634.Draft.SideRun Erdos634.Draft.BRPFW4S7 Erdos634.Draft.BRPFW4S7K3

set_option maxHeartbeats 800000
set_option maxRecDepth 8000

namespace Erdos634.Draft.BRPFW4

theorem cosAng_eq (p q r : Plane) (d1 d2 d3 c : ℝ) (h1 : dist p q = d1) (h2 : dist r q = d2) (h3 : dist p r = d3)
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hc : (d1 ^ 2 + d2 ^ 2 - d3 ^ 2) = 2 * d1 * d2 * c) :
    Real.cos (cornerAngle p q r) = c := by
  have h := EuclideanGeometry.law_cos p q r
  rw [h1, h2, h3] at h
  unfold cornerAngle
  have : 2 * d1 * d2 * Real.cos (EuclideanGeometry.angle p q r) = 2 * d1 * d2 * c := by nlinarith
  exact mul_left_cancel₀ (by positivity) this

theorem betaT23_mem : 0 ≤ betaT 2 3 ∧ betaT 2 3 ≤ Real.pi := by
  rw [betaT23]; exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

theorem alphaT23_pos : 0 < alphaT 2 3 := by
  rcases alphaT23_mem.1.lt_or_eq with h | h
  · exact h
  · exfalso; have := cos_alphaT23; rw [← h] at this; simp at this; norm_num at this

theorem betaT23_pos : 0 < betaT 2 3 := by
  rcases betaT23_mem.1.lt_or_eq with h | h
  · exact h
  · exfalso; have := cos_betaT23; rw [← h] at this; simp at this; norm_num at this

theorem rel23 : 3 * alphaT 2 3 + 2 * betaT 2 3 = Real.pi :=
  Erdos634.BaseBetaTargetCoord.modelAngle_rel ((2 : ℕ) : ℝ) ((3 : ℕ) : ℝ)

theorem mdist01 : dist (D126s.model.pts 0) (D126s.model.pts 1) = 9 := by
  rw [model_dist126, m126_d01]; norm_num
theorem mdist12 : dist (D126s.model.pts 1) (D126s.model.pts 2) = 6 := by
  rw [model_dist126, m126_d12]; norm_num
theorem mdist20 : dist (D126s.model.pts 2) (D126s.model.pts 0) = 5 := by
  rw [model_dist126, m126_d20]; norm_num

theorem model126_angle0 : D126s.model.angleAt 0 = alphaT 2 3 := by
  show cornerAngle (D126s.model.pts (0 + 1)) (D126s.model.pts 0) (D126s.model.pts (0 + 2)) = _
  have e1 : (0 : Fin 3) + 1 = 1 := rfl
  have e2 : (0 : Fin 3) + 2 = 2 := rfl
  rw [e1, e2]
  have hc := cosAng_eq (D126s.model.pts 1) (D126s.model.pts 0) (D126s.model.pts 2) 9 5 6 (7 / 9)
    (by rw [dist_comm]; exact mdist01) mdist20 mdist12 (by norm_num) (by norm_num) (by norm_num)
  exact Real.injOn_cos (cornerAngle_mem _ _ _) alphaT23_mem (hc.trans cos_alphaT23.symm)

theorem model126_angle1 : D126s.model.angleAt 1 = betaT 2 3 := by
  show cornerAngle (D126s.model.pts (1 + 1)) (D126s.model.pts 1) (D126s.model.pts (1 + 2)) = _
  have e1 : (1 : Fin 3) + 1 = 2 := rfl
  have e2 : (1 : Fin 3) + 2 = 0 := rfl
  rw [e1, e2]
  have hc := cosAng_eq (D126s.model.pts 2) (D126s.model.pts 1) (D126s.model.pts 0) 6 9 5 (23 / 27)
    (by rw [dist_comm]; exact mdist12) mdist01 mdist20
    (by norm_num) (by norm_num) (by norm_num)
  exact Real.injOn_cos (cornerAngle_mem _ _ _) betaT23_mem (hc.trans cos_betaT23.symm)

theorem model126_angle2 : D126s.model.angleAt 2 = 2 * alphaT 2 3 + betaT 2 3 := by
  have hs := Erdos634.Geometry.cornerAngle_sum D126s.model
  have h0 := model126_angle0
  have h1 := model126_angle1
  have := rel23
  show cornerAngle (D126s.model.pts (2 + 1)) (D126s.model.pts 2) (D126s.model.pts (2 + 2)) = _
  have e1 : (2 : Fin 3) + 1 = 0 := by decide
  have e2 : (2 : Fin 3) + 2 = 1 := by decide
  rw [e1, e2]
  change cornerAngle (D126s.model.pts 1) (D126s.model.pts 0) (D126s.model.pts 2) = alphaT 2 3 at h0
  change cornerAngle (D126s.model.pts 2) (D126s.model.pts 1) (D126s.model.pts 0) = betaT 2 3 at h1
  linarith

theorem hmodel126 : ∀ (i : Fin R126Tiling.tiles.length) (j : Fin 3),
    cornerAngle ((D126s.tile i).pts (j + 1)) ((D126s.tile i).pts j) ((D126s.tile i).pts (j + 2))
      ∈ ({alphaT 2 3, betaT 2 3, 2 * alphaT 2 3 + betaT 2 3} : Finset ℝ) := by
  intro i j
  have hp := Erdos634.Draft.B633NC.congr_angle_perm (D126s.tiles_congruent i)
  have hmem : (D126s.tile i).angleAt j ∈ [D126s.model.angleAt 0, D126s.model.angleAt 1, D126s.model.angleAt 2] := by
    rw [← hp.mem_iff]
    fin_cases j <;> simp
  rw [model126_angle0, model126_angle1, model126_angle2] at hmem
  have : (D126s.tile i).angleAt j = cornerAngle ((D126s.tile i).pts (j + 1)) ((D126s.tile i).pts j) ((D126s.tile i).pts (j + 2)) := rfl
  rw [← this]
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem target126_angle2 : D126s.target.angleAt 2 = betaT 2 3 := by
  show cornerAngle (D126s.target.pts (2 + 1)) (D126s.target.pts 2) (D126s.target.pts (2 + 2)) = _
  have e1 : (2 : Fin 3) + 1 = 0 := by decide
  have e2 : (2 : Fin 3) + 2 = 1 := by decide
  rw [e1, e2]
  have hc := cosAng_eq (D126s.target.pts 0) (D126s.target.pts 2) (D126s.target.pts 1) 81 84 45 (23 / 27)
    tdist02 tdist12 tdist01 (by norm_num) (by norm_num) (by norm_num)
  exact Real.injOn_cos (cornerAngle_mem _ _ _) betaT23_mem (hc.trans cos_betaT23.symm)

theorem no_alpha_corner126 (k : Fin 3) (hk : D126s.target.angleAt k = betaT 2 3) (i : Fin R126Tiling.tiles.length) :
    (D126s.tile i).localAngle (D126s.target.pts k) ≠ alphaT 2 3 :=
  no_alpha_at_beta_corner D126s rfl rel23 hirr23 alphaT23_pos betaT23_pos hmodel126 k hk i

end Erdos634.Draft.BRPFW4

#print axioms Erdos634.Draft.BRPFW4.no_alpha_corner126
