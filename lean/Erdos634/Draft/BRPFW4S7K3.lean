import Mathlib
import Erdos634.Draft.BRPFW4Bridge7
import Erdos634.Draft.BRPFW4S7Wit
import Erdos634.R126TilingBridge
import Erdos634.Z2Real
import Erdos634.Realizable
import Erdos634.GammaTrapLt
import Erdos634.Draft.FluxWitness
import Erdos634.BaseBetaE1

/-!
# BRPF W4, S7 (module K3): printed Lemma 32 on a REAL dissection with `k = 3`

NOTE, UNAUDITED.  Credit: Beeson-Rosu (arXiv 2607.23453 v3, Section 11, Lemma 32), Beeson, Laczkovich, Bonfioli, Zhang, Paliy, Herdt.  Formalization debt, not progress on the /goal outcomes.

Dissection: `D126s` = the certified N = 126 tiling (`R126TilingBridge.dissection`, target (45,81,84), tile `(6,5,9)` scaled by 81) scaled by `1/81`: tile `(6,5,9) = (km, k^2-m^2, k^2)` with `k = 3`, `m = 2`
(`cos alpha = 7/9`, `cos beta = 23/27`, `cos gamma = -1/3`, `gamma = 2 alpha + beta > pi/2`, the paper's W4 tile), target vertices `(0,0)`, `(45,0)`, `(17, 56 sqrt 2)` (acute).
Instance: tiles 8 and 10 on the base `y = 0`: `U = (27,0)`, `e = (1,0)`, `j0 = (7/9, 4 sqrt 2 / 9)`, `n = 2 < k = 3` (two `c` edges, the run ends at the target vertex `(45, 0)`), `r = 1 < s = 2 <= n`.
Every hypothesis of `PrintedL32` is proved (`L32_hypotheses_witnessed`): sides, `alpha` irrational (`BaseBetaE1.tile_alpha_irrational`, `sin(alpha/2) = 1/3`), the no-gamma-at-a-target-vertex condition (all target angles are acute, `gamma > pi/2`),
unit vectors, `S` a side of `T`, `CRun`, `n < k`, `StoppedAt`, `Tile1`, `1 <= r < s <= n`.  `L32_on_126` is `printedL32` applied; `trap126` shows the trapezoid `T(2,1)` actually OCCURS (tiles 8, 10, 11), so
`no_eastB_126`: no tile has a `b` edge east on the row `l_1` from `x(0,1)`: the lemma has real content on this instance.
-/

open scoped Classical
namespace Erdos634.Draft.BRPFW4S7K3
open Erdos634.Geometry Erdos634.CertCoord Erdos634.R126TilingBridge Erdos634.Z2Real Erdos634.Realizable
  Erdos634.Draft.BRPFW4 Erdos634.Draft.SideRun Erdos634.Draft.BRPFW4S7
set_option maxHeartbeats 800000
set_option maxRecDepth 8000

theorem cornerAngle_mem (p q r : Plane) : 0 ≤ cornerAngle p q r ∧ cornerAngle p q r ≤ Real.pi :=
  ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩

noncomputable def s2 : ℝ := Real.sqrt 2
theorem s2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
theorem s2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)

noncomputable def D126s : CongruentDissection R126Tiling.tiles.length :=
  scaleDissection (mkPt 0 0) (1/81) (by norm_num) Erdos634.R126TilingBridge.dissection

theorem hom_mk81 (x y : ℝ) : homothetyEquiv (mkPt 0 0) (1/81) (by norm_num) (mkPt x y) = mkPt (x/81) (y/81) := by
  rw [homothetyEquiv_apply, AffineMap.homothety_apply]
  ext i; fin_cases i <;> simp [mkPt, EuclideanSpace.equiv, vsub_eq_sub, vadd_eq_add] <;> ring

theorem tile_pt126 (i : Fin R126Tiling.tiles.length) (k : Fin 3) (a b c d : ℤ)
    (h : vertexOf (R126Tiling.tiles[i.val]) k = (a, b, c, d)) :
    (D126s.tile i).pts k = mkPt (((a : ℝ) + (b : ℝ) * s2) / 81) (((c : ℝ) + (d : ℝ) * s2) / 81) := by
  show homothetyEquiv (mkPt 0 0) (1/81) (by norm_num) ((pieceAt i).pts k) = _
  have := pieceTri_pts (R126Tiling.tiles[i.val]) (List.getElem_mem i.isLt) k
  unfold pieceAt; rw [this, hom_mk81]
  have : toZPt (vertexOf (R126Tiling.tiles[i.val]) k) = (a, b, c, d) := h
  rw [this]; rfl

theorem target_pt126 (k : Fin 3) (x y : ℝ) (h : targetTri.pts k = mkPt x y) :
    D126s.target.pts k = mkPt (x/81) (y/81) := by
  show homothetyEquiv (mkPt 0 0) (1/81) (by norm_num) (targetTri.pts k) = _
  rw [h, hom_mk81]

theorem D126s_target0 : D126s.target.pts 0 = mkPt 0 0 := by
  rw [target_pt126 0 (toR (0,0)) (toR (0,0)) (by rw [targetTri_pts_eq]; rfl)]; simp [toR]
theorem D126s_target1 : D126s.target.pts 1 = mkPt 45 0 := by
  rw [target_pt126 1 (toR (3645,0)) (toR (0,0)) (by rw [targetTri_pts_eq]; rfl)]; simp [toR]; norm_num
theorem D126s_target2 : D126s.target.pts 2 = mkPt (17) (56 * s2) := by
  rw [target_pt126 2 (toR (1377,0)) (toR (0,4536)) (by rw [targetTri_pts_eq]; rfl)]; unfold toR s2
  apply s7_ext <;> simp [mkPt] <;> ring

noncomputable abbrev M126 : Erdos634.Geometry.Tri := pieceTri headI_mem_tiles

theorem m126_d01 : dist (M126.pts 0) (M126.pts 1) = 729 := by
  have e : R126Tiling.dist2 (vertexOf R126Tiling.tiles.headI 0) (vertexOf R126Tiling.tiles.headI 1)
      = ((531441:ℤ),(0:ℤ)) := by decide
  exact Erdos634.Draft.FluxWitness.dist_of_sq' (by norm_num)
    (by rw [pieceTri_dist_sq _ headI_mem_tiles 0 1, e]; simp [toR]; norm_num)
theorem m126_d12 : dist (M126.pts 1) (M126.pts 2) = 486 := by
  have e : R126Tiling.dist2 (vertexOf R126Tiling.tiles.headI 1) (vertexOf R126Tiling.tiles.headI 2)
      = ((236196:ℤ),(0:ℤ)) := by decide
  exact Erdos634.Draft.FluxWitness.dist_of_sq' (by norm_num)
    (by rw [pieceTri_dist_sq _ headI_mem_tiles 1 2, e]; simp [toR]; norm_num)
theorem m126_d20 : dist (M126.pts 2) (M126.pts 0) = 405 := by
  have e : R126Tiling.dist2 (vertexOf R126Tiling.tiles.headI 2) (vertexOf R126Tiling.tiles.headI 0)
      = ((164025:ℤ),(0:ℤ)) := by decide
  exact Erdos634.Draft.FluxWitness.dist_of_sq' (by norm_num)
    (by rw [pieceTri_dist_sq _ headI_mem_tiles 2 0, e]; simp [toR]; norm_num)

theorem model_pts126 (k : Fin 3) : D126s.model.pts k = homothetyEquiv (mkPt 0 0) (1/81) (by norm_num) (M126.pts k) := rfl

theorem model_dist126 (i j : Fin 3) : dist (D126s.model.pts i) (D126s.model.pts j) = dist (M126.pts i) (M126.pts j) / 81 := by
  rw [model_pts126, model_pts126, homothetyEquiv_dist]; rw [abs_of_pos (by norm_num)]; ring

theorem hasSides_model126 : Erdos634.Draft.FDBBaseBetaE1.HasSides D126s.model (((2:ℕ):ℝ) * ((3:ℕ):ℝ))
    (((3:ℕ):ℝ) ^ 2 - ((2:ℕ):ℝ) ^ 2) (((3:ℕ):ℝ) ^ 2) := by
  refine ⟨1, ?_, ?_, ?_⟩
  · show dist (D126s.model.pts 1) (D126s.model.pts 2) = _
    rw [model_dist126, m126_d12]; norm_num
  · show dist (D126s.model.pts 2) (D126s.model.pts 0) = _
    rw [model_dist126, m126_d20]; norm_num
  · show dist (D126s.model.pts 0) (D126s.model.pts 1) = _
    rw [model_dist126, m126_d01]; norm_num

theorem betaT23 : betaT 2 3 = Real.arccos (23 / 27) := by
  show Erdos634.BaseBetaTargetCoord.modelBeta ((2:ℕ):ℝ) ((3:ℕ):ℝ) = _
  unfold Erdos634.BaseBetaTargetCoord.modelBeta Erdos634.BaseBetaTargetCoord.baseLen Erdos634.BaseBetaTargetCoord.Nq
  norm_num

theorem cos_betaT23 : Real.cos (betaT 2 3) = 23 / 27 := by
  rw [betaT23, Real.cos_arccos (by norm_num) (by norm_num)]

theorem alphaT23_eq : alphaT 2 3 = Real.arccos (7 / 9) := by
  have hb0 : 0 ≤ betaT 2 3 := by rw [betaT23]; exact Real.arccos_nonneg _
  have hbl : betaT 2 3 ≤ Real.pi / 2 := by rw [betaT23]; exact Real.arccos_le_pi_div_two.mpr (by norm_num)
  have ha0 : 0 ≤ Real.arccos (7 / 9) := Real.arccos_nonneg _
  have hc : Real.cos (Real.arccos (7 / 9)) = 7 / 9 := Real.cos_arccos (by norm_num) (by norm_num)
  have hlt : Real.arccos (7 / 9) < Real.pi / 3 := by
    by_contra h; rw [not_lt] at h
    have := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (Real.arccos_le_pi _) h
    rw [Real.cos_pi_div_three, hc] at this; norm_num at this
  have c3 : Real.cos (3 * Real.arccos (7 / 9)) = -329 / 729 := by rw [Real.cos_three_mul, hc]; norm_num
  have c2 : Real.cos (Real.pi - 2 * betaT 2 3) = -329 / 729 := by
    rw [Real.cos_pi_sub, Real.cos_two_mul, cos_betaT23]; norm_num
  have hpi := Real.pi_pos
  have := Real.injOn_cos ⟨by positivity, by linarith⟩ ⟨by linarith, by linarith⟩ (c3.trans c2.symm)
  show (Real.pi - 2 * betaT 2 3) / 3 = _
  linarith

theorem cos_alphaT23 : Real.cos (alphaT 2 3) = 7 / 9 := by
  rw [alphaT23_eq, Real.cos_arccos (by norm_num) (by norm_num)]

theorem alphaT23_mem : 0 ≤ alphaT 2 3 ∧ alphaT 2 3 ≤ Real.pi := by
  rw [alphaT23_eq]; exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

theorem hirr23 : ¬ ∃ q : ℚ, alphaT 2 3 = (q : ℝ) * Real.pi := by
  apply Erdos634.BaseBetaE1.tile_alpha_irrational 2 3 (by norm_num) (by norm_num)
  have h0 : 0 ≤ Real.sin (alphaT 2 3 / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [alphaT23_mem.1]) (by linarith [alphaT23_mem.2, Real.pi_pos])
  have hdouble := Real.cos_two_mul (alphaT 2 3 / 2)
  rw [show 2 * (alphaT 2 3 / 2) = alphaT 2 3 by ring, cos_alphaT23] at hdouble
  have hsc := Real.sin_sq_add_cos_sq (alphaT 2 3 / 2)
  have hs2 : Real.sin (alphaT 2 3 / 2) ^ 2 = 1 / 9 := by nlinarith
  have hprod : (Real.sin (alphaT 2 3 / 2) - 1 / 3) * (Real.sin (alphaT 2 3 / 2) + 1 / 3) = 0 := by
    linear_combination hs2
  rcases mul_eq_zero.mp hprod with h | h
  · push_cast; linarith
  · exfalso; linarith

theorem angle_lt_half_pi (p q r : Plane) (d1 d2 d3 : ℝ) (hd1 : dist p q = d1) (hd2 : dist r q = d2) (hd3 : dist p r = d3)
    (h1 : 0 < d1) (h2 : 0 < d2) (h : d3 ^ 2 < d1 ^ 2 + d2 ^ 2) : cornerAngle p q r < Real.pi / 2 := by
  by_contra hc
  rw [not_lt] at hc
  have hl := EuclideanGeometry.law_cos p q r
  rw [hd1, hd2, hd3] at hl
  have hcos : Real.cos (cornerAngle p q r) ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le hc (by have := EuclideanGeometry.angle_le_pi p q r; unfold cornerAngle; linarith [Real.pi_pos])
  unfold cornerAngle at hcos
  nlinarith [mul_pos h1 h2]

theorem gammaT23_gt : Real.pi / 2 < gammaT 2 3 := by
  have hα : alphaT 2 3 < Real.pi / 4 := by
    by_contra h; rw [not_lt] at h
    have := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) alphaT23_mem.2 h
    rw [Real.cos_pi_div_four, cos_alphaT23] at this
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hβ : betaT 2 3 < Real.pi / 4 := by
    by_contra h; rw [not_lt] at h
    have hb : betaT 2 3 ≤ Real.pi := by rw [betaT23]; exact Real.arccos_le_pi _
    have := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hb h
    rw [Real.cos_pi_div_four, cos_betaT23] at this
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  unfold gammaT; linarith

theorem target_angleAt126 (k : Fin 3) : D126s.target.angleAt k = targetTri.angleAt k := by
  show cornerAngle _ _ _ = cornerAngle _ _ _
  show cornerAngle (homothetyEquiv _ _ _ (targetTri.pts (k + 1))) (homothetyEquiv _ _ _ (targetTri.pts k)) (homothetyEquiv _ _ _ (targetTri.pts (k + 2))) = _
  exact Erdos634.Draft.ThmDRun.angle_homothety _ _ _ (by norm_num) _ _ _

theorem tdist01 : dist (D126s.target.pts 0) (D126s.target.pts 1) = 45 := by
  rw [D126s_target0, D126s_target1, dist_mk]; rw [show ((0:ℝ) - 45) ^ 2 + (0 - 0) ^ 2 = 45 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
theorem tdist02 : dist (D126s.target.pts 0) (D126s.target.pts 2) = 81 := by
  rw [D126s_target0, D126s_target2, dist_mk]
  rw [show ((0:ℝ) - 17) ^ 2 + (0 - 56 * s2) ^ 2 = 81 ^ 2 by have := s2_sq; nlinarith]; exact Real.sqrt_sq (by norm_num)
theorem tdist12 : dist (D126s.target.pts 1) (D126s.target.pts 2) = 84 := by
  rw [D126s_target1, D126s_target2, dist_mk]
  rw [show ((45:ℝ) - 17) ^ 2 + (0 - 56 * s2) ^ 2 = 84 ^ 2 by have := s2_sq; nlinarith]; exact Real.sqrt_sq (by norm_num)

theorem target_corner_lt (k : Fin 3) : D126s.target.angleAt k < Real.pi / 2 := by
  fin_cases k
  · show cornerAngle (D126s.target.pts (0 + 1)) (D126s.target.pts 0) (D126s.target.pts (0 + 2)) < _
    exact angle_lt_half_pi _ _ _ 45 81 84 (by rw [dist_comm]; exact tdist01) (by rw [dist_comm]; exact tdist02)
      (by exact tdist12) (by norm_num) (by norm_num) (by norm_num)
  · show cornerAngle (D126s.target.pts (1 + 1)) (D126s.target.pts 1) (D126s.target.pts (1 + 2)) < _
    exact angle_lt_half_pi _ _ _ 84 45 81 (by rw [dist_comm]; exact tdist12) (by exact tdist01)
      (by rw [dist_comm]; exact tdist02) (by norm_num) (by norm_num) (by norm_num)
  · show cornerAngle (D126s.target.pts (2 + 1)) (D126s.target.pts 2) (D126s.target.pts (2 + 2)) < _
    exact angle_lt_half_pi _ _ _ 81 84 45 (by exact tdist02) (by exact tdist12) (by exact tdist01) (by norm_num) (by norm_num) (by norm_num)

theorem hnoG126 : ∀ (t : Fin R126Tiling.tiles.length) (i : Fin 3),
    (D126s.tile t).pts i ∈ Set.range D126s.target.pts → (D126s.tile t).localAngle ((D126s.tile t).pts i) ≠ gammaT 2 3 := by
  intro t i ⟨k, hk⟩
  rw [← hk]
  have := Erdos634.Geometry.Dissection.localAngle_le_corner D126s.toDissection t k
  have hlt := (target_corner_lt k).trans gammaT23_gt
  intro heq
  have h2 : D126s.target.angleAt k = cornerAngle (D126s.target.pts (k + 1)) (D126s.target.pts k) (D126s.target.pts (k + 2)) := rfl
  rw [← h2] at this
  rw [heq] at this
  exact absurd (this.trans_lt hlt) (lt_irrefl _)

/-! ## The instance (k = 3, m = 2, n = 2): tiles 8 and 10 of the 126-tiling, scaled by 1/81; `U = (27, 0)`, the run ends at the target vertex `(45, 0)` -/

noncomputable def jU3 : Plane := mkPt (7 / 9) (4 * s2 / 9)

theorem norm_jU3 : ‖jU3‖ = 1 := by
  unfold jU3; rw [norm_mk, show (7 / 9 : ℝ) ^ 2 + (4 * s2 / 9) ^ 2 = 1 by have := s2_sq; nlinarith]; simp

theorem cross_eU_jU3 : 0 < cross eU jU3 := by
  rw [cross_eU]; unfold jU3; simp [mkPt]; have := s2_pos; positivity

theorem hside126 (x : ℝ) : ∀ y ∈ D126s.target.carrier, 0 ≤ cross eU (y - mkPt x 0) := by
  apply side_halfplane
  intro i
  rw [cross_eU]
  have := s2_pos
  fin_cases i
  · show 0 ≤ (D126s.target.pts 0 - mkPt x 0) 1
    rw [D126s_target0]; simp [mkPt]
  · show 0 ≤ (D126s.target.pts 1 - mkPt x 0) 1
    rw [D126s_target1]; simp [mkPt]
  · show 0 ≤ (D126s.target.pts 2 - mkPt x 0) 1
    rw [D126s_target2]; simp [mkPt]; positivity

def i8 : Fin R126Tiling.tiles.length := ⟨8, by decide⟩
def i10 : Fin R126Tiling.tiles.length := ⟨10, by decide⟩
def i11 : Fin R126Tiling.tiles.length := ⟨11, by decide⟩

theorem t8_0 : (D126s.tile i8).pts 0 = mkPt 27 0 := by
  rw [tile_pt126 i8 0 2187 0 0 0 (by decide)]; apply s7_ext <;> simp [mkPt] <;> norm_num
theorem t8_1 : (D126s.tile i8).pts 1 = mkPt (27 + 9) 0 := by
  rw [tile_pt126 i8 1 2916 0 0 0 (by decide)]; apply s7_ext <;> simp [mkPt] <;> norm_num
theorem t8_2 : (D126s.tile i8).pts 2 = mkPt (27 + 35 / 9) (20 * s2 / 9) := by
  rw [tile_pt126 i8 2 2502 0 0 180 (by decide)]; apply s7_ext <;> simp [mkPt] <;> ring
theorem t10_0 : (D126s.tile i10).pts 0 = mkPt 36 0 := by
  rw [tile_pt126 i10 0 2916 0 0 0 (by decide)]; apply s7_ext <;> simp [mkPt] <;> norm_num
theorem t10_1 : (D126s.tile i10).pts 1 = mkPt (36 + 9) 0 := by
  rw [tile_pt126 i10 1 3645 0 0 0 (by decide)]; apply s7_ext <;> simp [mkPt] <;> norm_num
theorem t10_2 : (D126s.tile i10).pts 2 = mkPt (36 + 35 / 9) (20 * s2 / 9) := by
  rw [tile_pt126 i10 2 3231 0 0 180 (by decide)]; apply s7_ext <;> simp [mkPt] <;> ring

theorem hasV_tile {N : ℕ} {D : CongruentDissection N} {t : Fin N} {A B C : Plane}
    (h0 : (D.tile t).pts 0 = A) (h1 : (D.tile t).pts 1 = B) (h2 : (D.tile t).pts 2 = C) : HasV D t A B C :=
  ⟨0, 1, 2, by decide, by decide, by decide, h0, h1, h2⟩

theorem angle126 {N : ℕ} {D : CongruentDissection N} {t : Fin N} {x : ℝ} (h0 : (D.tile t).pts 0 = mkPt x 0)
    (h1 : (D.tile t).pts 1 = mkPt (x + 9) 0) (h2 : (D.tile t).pts 2 = mkPt (x + 35 / 9) (20 * s2 / 9)) :
    (D.tile t).localAngle (mkPt x 0) = alphaT 2 3 := by
  rw [← h0, Tri.localAngle_vertex]
  show cornerAngle ((D.tile t).pts (0 + 1)) ((D.tile t).pts 0) ((D.tile t).pts (0 + 2)) = _
  have e1 : (0 : Fin 3) + 1 = 1 := rfl
  have e2 : (0 : Fin 3) + 2 = 2 := rfl
  rw [e1, e2]
  have h := EuclideanGeometry.law_cos ((D.tile t).pts 1) ((D.tile t).pts 0) ((D.tile t).pts 2)
  have d12 : dist ((D.tile t).pts 1) ((D.tile t).pts 2) = 6 := by
    rw [h1, h2, dist_mk, show ((x + 9 : ℝ) - (x + 35 / 9)) ^ 2 + (0 - 20 * s2 / 9) ^ 2 = 6 ^ 2 by
      have := s2_sq; nlinarith]
    exact Real.sqrt_sq (by norm_num)
  have d10 : dist ((D.tile t).pts 1) ((D.tile t).pts 0) = 9 := by
    rw [h1, h0, dist_mk, show ((x + 9 : ℝ) - x) ^ 2 + (0 - 0) ^ 2 = 9 ^ 2 by ring]
    exact Real.sqrt_sq (by norm_num)
  have d20 : dist ((D.tile t).pts 2) ((D.tile t).pts 0) = 5 := by
    rw [h2, h0, dist_mk, show ((x + 35 / 9 : ℝ) - x) ^ 2 + (20 * s2 / 9 - 0) ^ 2 = 5 ^ 2 by
      have := s2_sq; nlinarith]
    exact Real.sqrt_sq (by norm_num)
  rw [d12, d10, d20] at h
  have hc : Real.cos (cornerAngle ((D.tile t).pts 1) ((D.tile t).pts 0) ((D.tile t).pts 2)) = 7 / 9 := by
    unfold cornerAngle; nlinarith
  exact Real.injOn_cos (cornerAngle_mem _ _ _) alphaT23_mem (hc.trans cos_alphaT23.symm)

theorem crun126 : CRun D126s (((3 : ℕ) : ℝ) ^ 2) (mkPt 27 0) eU 2 := by
  refine ⟨fun i => if i = 0 then i8 else i10, fun i hi => ?_⟩
  have := s2_pos
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · refine ⟨mkPt (27 + 35 / 9) (20 * s2 / 9), ?_, ?_⟩
    · simp only [if_true]
      have hU : mkPt 27 0 + ((((0 : ℕ) : ℝ)) * (((3 : ℕ) : ℝ) ^ 2)) • eU = (D126s.tile i8).pts 0 := by
        rw [t8_0]; apply s7_ext <;> simp [eU, mkPt]
      have hV : mkPt 27 0 + ((((0 : ℕ) : ℝ) + 1) * (((3 : ℕ) : ℝ) ^ 2)) • eU = (D126s.tile i8).pts 1 := by
        rw [t8_1]; apply s7_ext <;> simp [eU, mkPt] <;> norm_num
      rw [hU, hV, ← t8_2]; exact hasV_tile rfl rfl rfl
    · unfold cross eU; simp [mkPt]; positivity
  · refine ⟨mkPt (36 + 35 / 9) (20 * s2 / 9), ?_, ?_⟩
    · simp only [show (1 : ℕ) ≠ 0 by norm_num, if_false]
      have hU : mkPt 27 0 + ((((1 : ℕ) : ℝ)) * (((3 : ℕ) : ℝ) ^ 2)) • eU = (D126s.tile i10).pts 0 := by
        rw [t10_0]; apply s7_ext <;> simp [eU, mkPt] <;> norm_num
      have hV : mkPt 27 0 + ((((1 : ℕ) : ℝ) + 1) * (((3 : ℕ) : ℝ) ^ 2)) • eU = (D126s.tile i10).pts 1 := by
        rw [t10_1]; apply s7_ext <;> simp [eU, mkPt] <;> norm_num
      rw [hU, hV, ← t10_2]; exact hasV_tile rfl rfl rfl
    · unfold cross eU; simp [mkPt]; positivity

theorem stop126 : StoppedAt D126s (gammaT 2 3) (mkPt 27 0 + (((2 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) ^ 2)) • eU) eU := by
  left
  refine ⟨1, ?_⟩
  rw [D126s_target1]; apply s7_ext <;> simp [eU, mkPt] <;> norm_num

theorem tile1_126 : Tile1 D126s (alphaT 2 3) (((3 : ℕ) : ℝ) ^ 2) (((3 : ℕ) : ℝ) ^ 2 - ((2 : ℕ) : ℝ) ^ 2) (mkPt 27 0) eU jU3 := by
  refine ⟨cross_eU_jU3, i8, ?_, angle126 t8_0 t8_1 t8_2⟩
  have hc : mkPt 27 0 + (((3 : ℕ) : ℝ) ^ 2) • eU = (D126s.tile i8).pts 1 := by
    rw [t8_1]; apply s7_ext <;> simp [eU, mkPt] <;> norm_num
  have hb : mkPt 27 0 + ((((3 : ℕ) : ℝ) ^ 2 - ((2 : ℕ) : ℝ) ^ 2)) • jU3 = (D126s.tile i8).pts 2 := by
    rw [t8_2]; apply s7_ext <;> simp [jU3, mkPt] <;> norm_num <;> ring
  rw [hc, hb, ← t8_0]
  exact hasV_tile rfl rfl rfl

/-- **Printed Lemma 32 applied to a real dissection satisfying EVERY hypothesis** (`k = 3`, `m = 2`, `n = 2`, `r = 1`, `s = 2`). -/
theorem L32_on_126 :
    ¬ (Trap D126s (mkPt 27 0) eU jU3 (((3 : ℕ) : ℝ) ^ 2) (((3 : ℕ) : ℝ) ^ 2 - ((2 : ℕ) : ℝ) ^ 2) 2 1 ∧
       ∃ i0 : ℕ, i0 < 2 - 1 ∧ EastB D126s (mkPt 27 0) eU jU3 (((3 : ℕ) : ℝ) ^ 2) (((3 : ℕ) : ℝ) ^ 2 - ((2 : ℕ) : ℝ) ^ 2) 1 i0) :=
  printedL32 _ D126s 3 2 (mkPt 27 0) eU jU3 2 2 1 (by norm_num) (by norm_num) (by norm_num) hasSides_model126 hirr23 hnoG126
    norm_eU norm_jU3 (hside126 27) (by norm_num) crun126 (by norm_num) stop126 tile1_126 (by norm_num) (by norm_num) (by norm_num)

theorem xl_eq (i j : ℝ) : xl (mkPt 27 0) eU jU3 (((3 : ℕ) : ℝ) ^ 2) (((3 : ℕ) : ℝ) ^ 2 - ((2 : ℕ) : ℝ) ^ 2) i j
    = mkPt (27 + 9 * i + 35 * j / 9) (20 * s2 * j / 9) := by
  unfold xl; apply s7_ext <;> simp [eU, jU3, mkPt] <;> norm_num <;> ring

theorem t11_0 : (D126s.tile i11).pts 0 = mkPt 36 0 := by
  rw [tile_pt126 i11 0 2916 0 0 0 (by decide)]; apply s7_ext <;> simp [mkPt] <;> norm_num
theorem t11_1 : (D126s.tile i11).pts 1 = mkPt (36 + 35 / 9) (20 * s2 / 9) := by
  rw [tile_pt126 i11 1 3231 0 0 180 (by decide)]; apply s7_ext <;> simp [mkPt] <;> ring
theorem t11_2 : (D126s.tile i11).pts 2 = mkPt (27 + 35 / 9) (20 * s2 / 9) := by
  rw [tile_pt126 i11 2 2502 0 0 180 (by decide)]; apply s7_ext <;> simp [mkPt] <;> ring

/-- the trapezoid `T(2,1)` OCCURS in the real dissection (tiles 8, 10 = `Delta_{0,0}`, `Delta_{1,0}`, tile 11 = `nabla_{0,0}`) -/
theorem trap126 : Trap D126s (mkPt 27 0) eU jU3 (((3 : ℕ) : ℝ) ^ 2) (((3 : ℕ) : ℝ) ^ 2 - ((2 : ℕ) : ℝ) ^ 2) 2 1 := by
  refine ⟨fun i j hj hij => ?_, fun i j hj hij => ?_⟩
  · have hj0 : j = 0 := by omega
    subst hj0
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · refine ⟨i8, ?_⟩
      simp only [xl_eq]
      have := t8_0; have := t8_1; have := t8_2
      rw [show mkPt (27 + 9 * ((0:ℕ):ℝ) + 35 * ((0:ℕ):ℝ) / 9) (20 * s2 * ((0:ℕ):ℝ) / 9) = (D126s.tile i8).pts 0 by rw [t8_0]; apply s7_ext <;> simp [mkPt],
        show mkPt (27 + 9 * (((0:ℕ):ℝ) + 1) + 35 * ((0:ℕ):ℝ) / 9) (20 * s2 * ((0:ℕ):ℝ) / 9) = (D126s.tile i8).pts 1 by rw [t8_1]; apply s7_ext <;> simp [mkPt] <;> norm_num,
        show mkPt (27 + 9 * ((0:ℕ):ℝ) + 35 * (((0:ℕ):ℝ) + 1) / 9) (20 * s2 * (((0:ℕ):ℝ) + 1) / 9) = (D126s.tile i8).pts 2 by rw [t8_2]; apply s7_ext <;> simp [mkPt] <;> ring]
      exact hasV_tile rfl rfl rfl
    · refine ⟨i10, ?_⟩
      simp only [xl_eq]
      rw [show mkPt (27 + 9 * ((1:ℕ):ℝ) + 35 * ((0:ℕ):ℝ) / 9) (20 * s2 * ((0:ℕ):ℝ) / 9) = (D126s.tile i10).pts 0 by rw [t10_0]; apply s7_ext <;> simp [mkPt] <;> norm_num,
        show mkPt (27 + 9 * (((1:ℕ):ℝ) + 1) + 35 * ((0:ℕ):ℝ) / 9) (20 * s2 * ((0:ℕ):ℝ) / 9) = (D126s.tile i10).pts 1 by rw [t10_1]; apply s7_ext <;> simp [mkPt] <;> norm_num,
        show mkPt (27 + 9 * ((1:ℕ):ℝ) + 35 * (((0:ℕ):ℝ) + 1) / 9) (20 * s2 * (((0:ℕ):ℝ) + 1) / 9) = (D126s.tile i10).pts 2 by rw [t10_2]; apply s7_ext <;> simp [mkPt] <;> ring]
      exact hasV_tile rfl rfl rfl
  · have hj0 : j = 0 := by omega
    have hi0 : i = 0 := by omega
    subst hj0; subst hi0
    refine ⟨i11, ?_⟩
    simp only [xl_eq]
    rw [show mkPt (27 + 9 * (((0:ℕ):ℝ) + 1) + 35 * ((0:ℕ):ℝ) / 9) (20 * s2 * ((0:ℕ):ℝ) / 9) = (D126s.tile i11).pts 0 by rw [t11_0]; apply s7_ext <;> simp [mkPt] <;> norm_num,
      show mkPt (27 + 9 * ((0:ℕ):ℝ) + 35 * (((0:ℕ):ℝ) + 1) / 9) (20 * s2 * (((0:ℕ):ℝ) + 1) / 9) = (D126s.tile i11).pts 2 by rw [t11_2]; apply s7_ext <;> simp [mkPt] <;> ring,
      show mkPt (27 + 9 * (((0:ℕ):ℝ) + 1) + 35 * (((0:ℕ):ℝ) + 1) / 9) (20 * s2 * (((0:ℕ):ℝ) + 1) / 9) = (D126s.tile i11).pts 1 by rw [t11_1]; apply s7_ext <;> simp [mkPt] <;> ring]
    exact ⟨0, 2, 1, by decide, by decide, by decide, rfl, rfl, rfl⟩

/-- hence the other conjunct fails: no `EastB` tile (the lemma has real content on this instance) -/
theorem no_eastB_126 : ¬ ∃ i0 : ℕ, i0 < 2 - 1 ∧ EastB D126s (mkPt 27 0) eU jU3 (((3 : ℕ) : ℝ) ^ 2) (((3 : ℕ) : ℝ) ^ 2 - ((2 : ℕ) : ℝ) ^ 2) 1 i0 :=
  fun h => L32_on_126 ⟨trap126, h⟩

/-- **Every hypothesis of `PrintedL32` is satisfied by a real `CongruentDissection`** (the 126-tiling scaled by `1/81`, tile `(6,5,9)`, `k = 3`, `m = 2`, `n = 2`, `r = 1`, `s = 2`). -/
theorem L32_hypotheses_witnessed : ∃ (N : ℕ) (D : CongruentDissection N) (k m : ℕ) (U e j0 : Plane) (n s r : ℕ),
    1 ≤ m ∧ m < k ∧ Nat.Coprime m k ∧
    Erdos634.Draft.FDBBaseBetaE1.HasSides D.model ((m : ℝ) * k) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((k : ℝ) ^ 2) ∧
    ¬ (∃ q : ℚ, alphaT m k = (q : ℝ) * Real.pi) ∧
    (∀ t (i : Fin 3), (D.tile t).pts i ∈ Set.range D.target.pts → (D.tile t).localAngle ((D.tile t).pts i) ≠ gammaT m k) ∧
    ‖e‖ = 1 ∧ ‖j0‖ = 1 ∧ (∀ y ∈ D.target.carrier, 0 ≤ cross e (y - U)) ∧ 1 ≤ n ∧
    CRun D ((k : ℝ) ^ 2) U e n ∧ n < k ∧ StoppedAt D (gammaT m k) (U + ((n : ℝ) * (k : ℝ) ^ 2) • e) e ∧
    Tile1 D (alphaT m k) ((k : ℝ) ^ 2) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) U e j0 ∧ 1 ≤ r ∧ r < s ∧ s ≤ n :=
  ⟨_, D126s, 3, 2, mkPt 27 0, eU, jU3, 2, 2, 1, by norm_num, by norm_num, by norm_num, hasSides_model126, hirr23, hnoG126,
    norm_eU, norm_jU3, hside126 27, by norm_num, crun126, by norm_num, stop126, tile1_126, by norm_num, by norm_num, by norm_num⟩

end Erdos634.Draft.BRPFW4S7K3

#print axioms Erdos634.Draft.BRPFW4S7K3.L32_on_126
#print axioms Erdos634.Draft.BRPFW4S7K3.L32_hypotheses_witnessed
#print axioms Erdos634.Draft.BRPFW4S7K3.trap126
#print axioms Erdos634.Draft.BRPFW4S7K3.no_eastB_126


