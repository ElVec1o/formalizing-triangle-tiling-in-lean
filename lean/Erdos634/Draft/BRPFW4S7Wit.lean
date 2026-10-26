import Mathlib
import Erdos634.Draft.BRPFW4Bridge5
import Erdos634.Draft.BRPFW4Wit1
import Erdos634.Draft.FluxCWitness99
import Erdos634.Tiling99Bridge
import Erdos634.Realizable
import Erdos634.GammaTrapLt
import Erdos634.WallChain
import Erdos634.Draft.ThmDScale

/-!
# BRPF W4, S7 (module Wit): printed Lemma 33 on a REAL dissection satisfying every hypothesis

NOTE, UNAUDITED.  Credit: Beeson-Rosu (arXiv 2607.23453 v3, Section 11, Lemma 33), Beeson, Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
Formalization debt, not progress on the /goal outcomes.

Dissection: `D99s` = the certified 99-tiling (`Tiling99Bridge.dissection`, tile `(32,48,64)`) scaled by `1/16` about the origin, so the tile is `(2,3,4) = (km, k^2-m^2, k^2)`, `k = 2`, `m = 1`,
target the isosceles triangle with vertices `(0,0)`, `(33,0)`, `(33/2, 9 sqrt 15 / 2)`, angles `(beta, beta, 3 alpha)`.
Instance: tile 19, vertices `(29,0)`, `(33,0)`, `(29 + 21/8, 3 sqrt 15 / 8)`; `U = (29,0)`, `e = (1,0)`, `j0 = (7/8, sqrt 15 / 8)`, `n = 1 < k = 2`; the run (one `c` edge) ends at the target vertex `(33,0)`.
Every hypothesis of `PrintedL33` is proved: sides, `alpha` irrational (`FluxGridWitness.alpha44_irr`), `hnoG` (a tile angle at a target vertex is at most the target corner angle, `localAngle_le_corner`,
and all target angles `beta, beta, 3 alpha` are `< gamma`), unit vectors, `S` is a side of `T` (target in the half-plane), `CRun`, `n < k`, `StoppedAt`, `Tile1`.  Then `printedL33` applied gives `L33_on_99`.
Honest scope: the corpus has real tilings only for `k = 2` (tile `(2,3,4)`: 28, 44, 63, 77, 84, 99); `n < k` forces `n = 1`; the conclusion of Lemma 33 is a negative statement about tiles at `U`.
-/

open scoped Classical
namespace Erdos634.Draft.BRPFW4S7
open Erdos634.Geometry Erdos634.CertCoord Erdos634.Tiling99Bridge Erdos634.Z15Real Erdos634.Realizable
  Erdos634.Draft.FluxCWitness99 Erdos634.Draft.FluxGridWitness Erdos634.Draft.BRPFW4 Erdos634.Draft.SideRun
set_option maxHeartbeats 800000

noncomputable def s15 : ℝ := Real.sqrt 15
theorem s15_sq : s15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
theorem s15_pos : 0 < s15 := Real.sqrt_pos.mpr (by norm_num)

noncomputable def D99s : CongruentDissection Tiling99.tiles.length :=
  scaleDissection (mkPt 0 0) (1/16) (by norm_num) Erdos634.Tiling99Bridge.dissection

theorem hom_mk (x y : ℝ) : homothetyEquiv (mkPt 0 0) (1/16) (by norm_num) (mkPt x y) = mkPt (x/16) (y/16) := by
  rw [homothetyEquiv_apply, AffineMap.homothety_apply]
  ext i; fin_cases i <;> simp [mkPt, EuclideanSpace.equiv, vsub_eq_sub, vadd_eq_add] <;> ring

theorem tile_pt (i : Fin Tiling99.tiles.length) (k : Fin 3) (a b c d : ℤ)
    (h : vertexOf (Tiling99.tiles[i.val]) k = (a, b, c, d)) :
    (D99s.tile i).pts k = mkPt (((a : ℝ) + (b : ℝ) * s15) / 16) (((c : ℝ) + (d : ℝ) * s15) / 16) := by
  show homothetyEquiv (mkPt 0 0) (1/16) (by norm_num) ((pieceAt i).pts k) = _
  have := pieceTri_pts (Tiling99.tiles[i.val]) (List.getElem_mem i.isLt) k
  unfold pieceAt; rw [this, hom_mk]
  have : toZPt (vertexOf (Tiling99.tiles[i.val]) k) = (a, b, c, d) := h
  rw [this]; rfl

theorem target_pt (k : Fin 3) (x y : ℝ) (h : targetTri.pts k = mkPt x y) :
    D99s.target.pts k = mkPt (x/16) (y/16) := by
  show homothetyEquiv (mkPt 0 0) (1/16) (by norm_num) (targetTri.pts k) = _
  rw [h, hom_mk]

theorem D99s_target0 : D99s.target.pts 0 = mkPt 0 0 := by
  rw [target_pt 0 0 0 t99_pts0]; norm_num
theorem D99s_target1 : D99s.target.pts 1 = mkPt 33 0 := by
  rw [target_pt 1 528 0 t99_pts1]; norm_num
theorem D99s_target2 : D99s.target.pts 2 = mkPt (33/2) (9 * s15 / 2) := by
  rw [target_pt 2 264 (72 * Real.sqrt 15) t99_pts2]; unfold s15; congr 1 <;> ring

theorem model_pts (k : Fin 3) : D99s.model.pts k = homothetyEquiv (mkPt 0 0) (1/16) (by norm_num) (M99.pts k) := rfl

theorem model_dist (i j : Fin 3) : dist (D99s.model.pts i) (D99s.model.pts j) = dist (M99.pts i) (M99.pts j) / 16 := by
  rw [model_pts, model_pts, homothetyEquiv_dist]; rw [abs_of_pos (by norm_num)]; ring

theorem hasSides_model : Erdos634.Draft.FDBBaseBetaE1.HasSides D99s.model (((1:ℕ):ℝ) * ((2:ℕ):ℝ))
    (((2:ℕ):ℝ) ^ 2 - ((1:ℕ):ℝ) ^ 2) (((2:ℕ):ℝ) ^ 2) := by
  refine ⟨Erdos634.Draft.FluxCWitness99.τ, ?_, ?_, ?_⟩
  · rw [Erdos634.Draft.FluxCWitness99.τ1, Erdos634.Draft.FluxCWitness99.τ2, model_dist, m99_d01]; norm_num
  · rw [Erdos634.Draft.FluxCWitness99.τ2, Erdos634.Draft.FluxCWitness99.τ0, model_dist, m99_d12]; norm_num
  · rw [Erdos634.Draft.FluxCWitness99.τ0, Erdos634.Draft.FluxCWitness99.τ1, model_dist, m99_d20]; norm_num

theorem cos_alphaT : Real.cos (alphaT 1 2) = 7 / 8 := by
  rw [← alpha_tw]; exact cos_alpha_tw

theorem alphaT_mem : 0 ≤ alphaT 1 2 ∧ alphaT 1 2 ≤ Real.pi := by
  rw [← alpha_tw]; exact ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩

theorem α44_mem : 0 ≤ α44 ∧ α44 ≤ Real.pi := cornerAngle_mem _ _ _
theorem β44_mem : 0 ≤ β44 ∧ β44 ≤ Real.pi := cornerAngle_mem _ _ _

theorem alphaT_eq : alphaT 1 2 = α44 :=
  Real.injOn_cos ⟨alphaT_mem.1, alphaT_mem.2⟩ ⟨α44_mem.1, α44_mem.2⟩
    (cos_alphaT.trans cos_α44.symm)

theorem betaT_eq : betaT 1 2 = β44 := by
  have hbeta : Erdos634.BaseBetaTargetCoord.modelBeta (1 : ℝ) 2 = Real.arccos (11 / 16) := by
    unfold Erdos634.BaseBetaTargetCoord.modelBeta Erdos634.BaseBetaTargetCoord.baseLen Erdos634.BaseBetaTargetCoord.Nq; norm_num
  have h0 : 0 ≤ β44 := β44_mem.1
  have h1 : β44 ≤ Real.pi := β44_mem.2
  show Erdos634.BaseBetaTargetCoord.modelBeta ((1:ℕ):ℝ) ((2:ℕ):ℝ) = β44
  push_cast
  rw [hbeta, ← cos_β44, Real.arccos_cos h0 h1]

theorem gammaT_eq : gammaT 1 2 = Real.pi - α44 - β44 := by
  unfold gammaT; rw [alphaT_eq, betaT_eq]

theorem alpha_pos : 0 < α44 := by
  rcases α44_mem.1.lt_or_eq with h | h
  · exact h
  · exfalso
    have : Real.cos α44 = 1 := by rw [← h]; simp
    rw [cos_α44] at this; norm_num at this

theorem alpha_lt_beta : α44 < β44 := by
  by_contra h
  have h' : β44 ≤ α44 := not_lt.mp h
  have := Real.cos_le_cos_of_nonneg_of_le_pi β44_mem.1 α44_mem.2 h'
  rw [cos_α44, cos_β44] at this; norm_num at this

theorem target_angleAt (k : Fin 3) : D99s.target.angleAt k = targetTri.angleAt k := by
  show cornerAngle _ _ _ = cornerAngle _ _ _
  show cornerAngle (homothetyEquiv _ _ _ (targetTri.pts (k + 1))) (homothetyEquiv _ _ _ (targetTri.pts k)) (homothetyEquiv _ _ _ (targetTri.pts (k + 2))) = _
  exact Erdos634.Draft.ThmDRun.angle_homothety _ _ _ (by norm_num) _ _ _

theorem target_angle_lt_gamma (k : Fin 3) : D99s.target.angleAt k < gammaT 1 2 := by
  rw [target_angleAt, gammaT_eq]
  have h3 := three_α_two_β
  have hα := alpha_pos
  have hab := alpha_lt_beta
  fin_cases k
  · show targetTri.angleAt 0 < _
    rw [t99_angle0]; linarith
  · show targetTri.angleAt 1 < _
    rw [t99_angle1]; linarith
  · show targetTri.angleAt 2 < _
    rw [t99_angle2]; linarith

theorem hnoG : ∀ (t : Fin Tiling99.tiles.length) (i : Fin 3),
    (D99s.tile t).pts i ∈ Set.range D99s.target.pts → (D99s.tile t).localAngle ((D99s.tile t).pts i) ≠ gammaT 1 2 := by
  intro t i ⟨k, hk⟩
  rw [← hk]
  have := Erdos634.Geometry.Dissection.localAngle_le_corner D99s.toDissection t k
  have hlt := target_angle_lt_gamma k
  intro heq
  have h2 : D99s.target.angleAt k = cornerAngle (D99s.target.pts (k + 1)) (D99s.target.pts k) (D99s.target.pts (k + 2)) := rfl
  rw [← h2] at this
  rw [heq] at this
  exact absurd (this.trans_lt hlt) (lt_irrefl _)

theorem hirr : ¬ ∃ q : ℚ, alphaT 1 2 = (q : ℝ) * Real.pi := by
  rw [alphaT_eq]; exact α44_irr

/-! ## Generic instance data: a tile of the scaled 99-tiling lying on the base `y = 0` with `alpha` at `(x, 0)`, `c` edge east, `b` edge along `j0 = (7/8, sqrt 15 / 8)` -/

theorem s7_ext {u w : Plane} (h0 : u 0 = w 0) (h1 : u 1 = w 1) : u = w := by
  ext i; fin_cases i <;> simpa

noncomputable def eU : Plane := mkPt 1 0
noncomputable def jU : Plane := mkPt (7 / 8) (s15 / 8)

theorem norm_mk (x y : ℝ) : ‖mkPt x y‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [← dist_zero_right]
  have : (0 : Plane) = mkPt 0 0 := by apply s7_ext <;> simp [mkPt]
  rw [this, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [sq_abs]

theorem norm_eU : ‖eU‖ = 1 := by unfold eU; rw [norm_mk]; simp
theorem norm_jU : ‖jU‖ = 1 := by
  unfold jU; rw [norm_mk, show (7 / 8 : ℝ) ^ 2 + (s15 / 8) ^ 2 = 1 by have := s15_sq; nlinarith]; simp

theorem cross_eU (v : Plane) : cross eU v = v 1 := by unfold cross eU; simp [mkPt]

theorem cross_eU_jU : 0 < cross eU jU := by
  rw [cross_eU]; unfold jU; simp [mkPt]; have := s15_pos; positivity

theorem side_halfplane (T : Erdos634.Geometry.Tri) (e U : Plane) (h : ∀ i, 0 ≤ cross e (T.pts i - U)) :
    ∀ y ∈ T.carrier, 0 ≤ cross e (y - U) := by
  intro y hy
  have := Erdos634.Geometry.Tri.carrier_subset_halfplane T (-(Erdos634.Geometry.crossL e)) (-(cross e U)) (fun i => by
    have hi := h i
    unfold cross at hi ⊢
    simp [Erdos634.Geometry.crossL_apply, cross] at hi ⊢
    linarith) y hy
  unfold cross at this ⊢
  simp [Erdos634.Geometry.crossL_apply, cross] at this ⊢
  linarith

theorem hside (x : ℝ) : ∀ y ∈ D99s.target.carrier, 0 ≤ cross eU (y - mkPt x 0) := by
  apply side_halfplane
  intro i
  rw [cross_eU]
  have := s15_pos
  fin_cases i
  · show 0 ≤ (D99s.target.pts 0 - mkPt x 0) 1
    rw [D99s_target0]; simp [mkPt]
  · show 0 ≤ (D99s.target.pts 1 - mkPt x 0) 1
    rw [D99s_target1]; simp [mkPt]
  · show 0 ≤ (D99s.target.pts 2 - mkPt x 0) 1
    rw [D99s_target2]; simp [mkPt]; positivity

section generic
variable {N : ℕ} {D : CongruentDissection N} {t : Fin N} {x : ℝ}

theorem gen_crun (h0 : (D.tile t).pts 0 = mkPt x 0) (h1 : (D.tile t).pts 1 = mkPt (x + 4) 0)
    (h2 : (D.tile t).pts 2 = mkPt (x + 21 / 8) (3 * s15 / 8)) :
    CRun D (((2 : ℕ) : ℝ) ^ 2) (mkPt x 0) eU 1 := by
  refine ⟨fun _ => t, fun i hi => ?_⟩
  have : i = 0 := by omega
  subst this
  refine ⟨mkPt (x + 21 / 8) (3 * s15 / 8), ?_, ?_⟩
  · have hU : mkPt x 0 + ((((0 : ℕ) : ℝ)) * (((2 : ℕ) : ℝ) ^ 2)) • eU = (D.tile t).pts 0 := by
      rw [h0]; apply s7_ext <;> simp [eU, mkPt]
    have hV : mkPt x 0 + ((((0 : ℕ) : ℝ) + 1) * (((2 : ℕ) : ℝ) ^ 2)) • eU = (D.tile t).pts 1 := by
      rw [h1]; apply s7_ext <;> simp [eU, mkPt] <;> norm_num <;> ring
    rw [hU, hV, ← h2]
    exact ⟨0, 1, 2, by decide, by decide, by decide, rfl, rfl, rfl⟩
  · have := s15_pos
    unfold cross eU; simp [mkPt]; positivity

theorem gen_angle (h0 : (D.tile t).pts 0 = mkPt x 0) (h1 : (D.tile t).pts 1 = mkPt (x + 4) 0)
    (h2 : (D.tile t).pts 2 = mkPt (x + 21 / 8) (3 * s15 / 8)) :
    (D.tile t).localAngle (mkPt x 0) = alphaT 1 2 := by
  rw [← h0, Tri.localAngle_vertex]
  show cornerAngle ((D.tile t).pts (0 + 1)) ((D.tile t).pts 0) ((D.tile t).pts (0 + 2)) = _
  have e1 : (0 : Fin 3) + 1 = 1 := rfl
  have e2 : (0 : Fin 3) + 2 = 2 := rfl
  rw [e1, e2]
  have h := EuclideanGeometry.law_cos ((D.tile t).pts 1) ((D.tile t).pts 0) ((D.tile t).pts 2)
  have d12 : dist ((D.tile t).pts 1) ((D.tile t).pts 2) = 2 := by
    rw [h1, h2, dist_mk, show ((x + 4 : ℝ) - (x + 21 / 8)) ^ 2 + (0 - 3 * s15 / 8) ^ 2 = 2 ^ 2 by
      have := s15_sq; nlinarith]
    exact Real.sqrt_sq (by norm_num)
  have d10 : dist ((D.tile t).pts 1) ((D.tile t).pts 0) = 4 := by
    rw [h1, h0, dist_mk, show ((x + 4 : ℝ) - x) ^ 2 + (0 - 0) ^ 2 = 4 ^ 2 by ring]
    exact Real.sqrt_sq (by norm_num)
  have d20 : dist ((D.tile t).pts 2) ((D.tile t).pts 0) = 3 := by
    rw [h2, h0, dist_mk, show ((x + 21 / 8 : ℝ) - x) ^ 2 + (3 * s15 / 8 - 0) ^ 2 = 3 ^ 2 by
      have := s15_sq; nlinarith]
    exact Real.sqrt_sq (by norm_num)
  rw [d12, d10, d20] at h
  have hc : Real.cos (cornerAngle ((D.tile t).pts 1) ((D.tile t).pts 0) ((D.tile t).pts 2)) = 7 / 8 := by
    unfold cornerAngle; nlinarith
  exact Real.injOn_cos (cornerAngle_mem _ _ _) alphaT_mem (hc.trans cos_alphaT.symm)

theorem gen_tile1 (h0 : (D.tile t).pts 0 = mkPt x 0) (h1 : (D.tile t).pts 1 = mkPt (x + 4) 0)
    (h2 : (D.tile t).pts 2 = mkPt (x + 21 / 8) (3 * s15 / 8)) :
    Tile1 D (alphaT 1 2) (((2 : ℕ) : ℝ) ^ 2) (((2 : ℕ) : ℝ) ^ 2 - ((1 : ℕ) : ℝ) ^ 2) (mkPt x 0) eU jU := by
  refine ⟨cross_eU_jU, t, ?_, gen_angle h0 h1 h2⟩
  have hc : mkPt x 0 + (((2 : ℕ) : ℝ) ^ 2) • eU = (D.tile t).pts 1 := by
    rw [h1]; apply s7_ext <;> simp [eU, mkPt] <;> norm_num <;> ring
  have hb : mkPt x 0 + ((((2 : ℕ) : ℝ) ^ 2 - ((1 : ℕ) : ℝ) ^ 2)) • jU = (D.tile t).pts 2 := by
    rw [h2]; apply s7_ext <;> simp [jU, mkPt] <;> norm_num <;> ring
  rw [hc, hb, ← h0]
  exact ⟨0, 1, 2, by decide, by decide, by decide, rfl, rfl, rfl⟩

end generic

/-! ## Tile 19 (`U = (29, 0)`, the run ends at the target vertex `(33, 0)`) -/

def i19 : Fin Tiling99.tiles.length := ⟨19, by decide⟩

theorem t19_0 : (D99s.tile i19).pts 0 = mkPt 29 0 := by
  rw [tile_pt i19 0 464 0 0 0 (by decide)]; apply s7_ext <;> simp [mkPt] <;> norm_num
theorem t19_1 : (D99s.tile i19).pts 1 = mkPt (29 + 4) 0 := by
  rw [tile_pt i19 1 528 0 0 0 (by decide)]; apply s7_ext <;> simp [mkPt] <;> norm_num
theorem t19_2 : (D99s.tile i19).pts 2 = mkPt (29 + 21 / 8) (3 * s15 / 8) := by
  rw [tile_pt i19 2 506 0 0 6 (by decide)]; apply s7_ext <;> simp [mkPt] <;> ring

theorem hstop19 : StoppedAt D99s (gammaT 1 2) (mkPt 29 0 + (((1 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) ^ 2)) • eU) eU := by
  left
  refine ⟨1, ?_⟩
  rw [D99s_target1]; apply s7_ext <;> simp [eU, mkPt] <;> norm_num

/-- **Printed Lemma 33 applied to a real dissection satisfying EVERY hypothesis.** -/
theorem L33_on_99 : ∀ (t0 : Fin Tiling99.tiles.length) (X Y : Plane) (d : ℝ), 0 < d →
    HasV D99s t0 (mkPt 29 0) X Y → X = mkPt 29 0 + d • jU → 0 < cross jU (Y - mkPt 29 0) →
    (dist X (mkPt 29 0) = ((1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) ∨ dist X (mkPt 29 0) = ((2 : ℕ) : ℝ) ^ 2) → False :=
  printedL33 _ D99s 2 1 (mkPt 29 0) eU jU 1 (by norm_num) (by norm_num) (by norm_num) hasSides_model hirr hnoG
    norm_eU norm_jU (hside 29) (le_refl 1) (gen_crun t19_0 t19_1 t19_2) (by norm_num) hstop19
    (gen_tile1 t19_0 t19_1 t19_2)

/-- **Every hypothesis of `PrintedL33` is satisfied by a real `CongruentDissection`** (the 99-tiling scaled by `1/16`, tile `(2,3,4)`, `k = 2`, `m = 1`, `n = 1`). -/
theorem L33_hypotheses_witnessed : ∃ (N : ℕ) (D : CongruentDissection N) (k m : ℕ) (U e j0 : Plane) (n : ℕ),
    1 ≤ m ∧ m < k ∧ Nat.Coprime m k ∧
    Erdos634.Draft.FDBBaseBetaE1.HasSides D.model ((m : ℝ) * k) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((k : ℝ) ^ 2) ∧
    ¬ (∃ q : ℚ, alphaT m k = (q : ℝ) * Real.pi) ∧
    (∀ t (i : Fin 3), (D.tile t).pts i ∈ Set.range D.target.pts → (D.tile t).localAngle ((D.tile t).pts i) ≠ gammaT m k) ∧
    ‖e‖ = 1 ∧ ‖j0‖ = 1 ∧ (∀ y ∈ D.target.carrier, 0 ≤ cross e (y - U)) ∧ 1 ≤ n ∧
    CRun D ((k : ℝ) ^ 2) U e n ∧ n < k ∧ StoppedAt D (gammaT m k) (U + ((n : ℝ) * (k : ℝ) ^ 2) • e) e ∧
    Tile1 D (alphaT m k) ((k : ℝ) ^ 2) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) U e j0 :=
  ⟨_, D99s, 2, 1, mkPt 29 0, eU, jU, 1, by norm_num, by norm_num, by norm_num, hasSides_model, hirr, hnoG, norm_eU, norm_jU,
    hside 29, le_refl 1, gen_crun t19_0 t19_1 t19_2, by norm_num, hstop19, gen_tile1 t19_0 t19_1 t19_2⟩

end Erdos634.Draft.BRPFW4S7

#print axioms Erdos634.Draft.BRPFW4S7.L33_on_99
#print axioms Erdos634.Draft.BRPFW4S7.L33_hypotheses_witnessed

