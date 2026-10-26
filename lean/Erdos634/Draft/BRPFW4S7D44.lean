import Mathlib
import Erdos634.Draft.BRPFW4S7Wit
import Erdos634.Draft.BRPFW4S7R
import Erdos634.Draft.BRPFW4S7Ctl2
import Erdos634.Tiling44Bridge
import Erdos634.Draft.FluxGridWitness
import Erdos634.Draft.FluxRow11Witness

/-!
# BRPF W4, S7 (module D44): the 44-tiling scaled by `1/8`, and the negative control for `1 <= n` of printed Lemma 33

NOTE, UNAUDITED.  Credit: Beeson-Rosu (arXiv 2607.23453 v3, Section 11, Lemma 33), Beeson, Laczkovich, Bonfioli, Zhang, Paliy, Herdt.  Formalization debt, not progress on the /goal outcomes.
`D44s` = `Tiling44Bridge.dissection` scaled by `1/8` (tile `(2,3,4)`).  `L33_control_n0`: with `n = 0` at the apex of the target (tiles 42, 41) every other hypothesis of `PrintedL33` holds and the conclusion fails,
so `1 <= n` cannot be dropped.
-/

open scoped Classical
namespace Erdos634.Draft.BRPFW4S7
open Erdos634.Geometry Erdos634.CertCoord Erdos634.Tiling44Bridge Erdos634.Z15Real Erdos634.Realizable
  Erdos634.Draft.FluxGridWitness Erdos634.Draft.BRPFW4 Erdos634.Draft.SideRun
set_option maxHeartbeats 800000
set_option maxRecDepth 8000

noncomputable def D44s : CongruentDissection Tiling44.tiles.length :=
  scaleDissection (mkPt 0 0) (1/8) (by norm_num) Erdos634.Tiling44Bridge.dissection

theorem hom_mk8 (x y : ℝ) : homothetyEquiv (mkPt 0 0) (1/8) (by norm_num) (mkPt x y) = mkPt (x/8) (y/8) := by
  rw [homothetyEquiv_apply, AffineMap.homothety_apply]
  ext i; fin_cases i <;> simp [mkPt, EuclideanSpace.equiv, vsub_eq_sub, vadd_eq_add] <;> ring

theorem tile_pt8 (i : Fin Tiling44.tiles.length) (k : Fin 3) (a b c d : ℤ)
    (h : vertexOf (Tiling44.tiles[i.val]) k = (a, b, c, d)) :
    (D44s.tile i).pts k = mkPt (((a : ℝ) + (b : ℝ) * s15) / 8) (((c : ℝ) + (d : ℝ) * s15) / 8) := by
  show homothetyEquiv (mkPt 0 0) (1/8) (by norm_num) ((pieceAt i).pts k) = _
  have := pieceTri_pts (Tiling44.tiles[i.val]) (List.getElem_mem i.isLt) k
  unfold pieceAt; rw [this, hom_mk8]
  have : toZPt (vertexOf (Tiling44.tiles[i.val]) k) = (a, b, c, d) := h
  rw [this]; rfl

theorem target_pt8 (k : Fin 3) (x y : ℝ) (h : targetTri.pts k = mkPt x y) :
    D44s.target.pts k = mkPt (x/8) (y/8) := by
  show homothetyEquiv (mkPt 0 0) (1/8) (by norm_num) (targetTri.pts k) = _
  rw [h, hom_mk8]

theorem D44s_target0 : D44s.target.pts 0 = mkPt 0 0 := by
  rw [target_pt8 0 (toR (0,0)) (toR (0,0)) (by rw [targetTri_pts_eq]; rfl)]; simp [toR]
theorem D44s_target1 : D44s.target.pts 1 = mkPt 22 0 := by
  rw [target_pt8 1 (toR (176,0)) (toR (0,0)) (by rw [targetTri_pts_eq]; rfl)]; simp [toR]; norm_num
theorem D44s_target2 : D44s.target.pts 2 = mkPt 11 (3 * s15) := by
  rw [target_pt8 2 (toR (88,0)) (toR (0,24)) (by rw [targetTri_pts_eq]; rfl)]; unfold toR s15
  apply s7_ext <;> simp [mkPt] <;> ring

theorem model_pts8 (k : Fin 3) : D44s.model.pts k = homothetyEquiv (mkPt 0 0) (1/8) (by norm_num) (M44.pts k) := rfl

theorem model_dist8 (i j : Fin 3) : dist (D44s.model.pts i) (D44s.model.pts j) = dist (M44.pts i) (M44.pts j) / 8 := by
  rw [model_pts8, model_pts8, homothetyEquiv_dist]; rw [abs_of_pos (by norm_num)]; ring

theorem hasSides_model8 : Erdos634.Draft.FDBBaseBetaE1.HasSides D44s.model (((1:ℕ):ℝ) * ((2:ℕ):ℝ))
    (((2:ℕ):ℝ) ^ 2 - ((1:ℕ):ℝ) ^ 2) (((2:ℕ):ℝ) ^ 2) := by
  refine ⟨Erdos634.Draft.FluxCWitness99.τ, ?_, ?_, ?_⟩
  · rw [Erdos634.Draft.FluxCWitness99.τ1, Erdos634.Draft.FluxCWitness99.τ2, model_dist8, m_d01]; norm_num
  · rw [Erdos634.Draft.FluxCWitness99.τ2, Erdos634.Draft.FluxCWitness99.τ0, model_dist8, m_d12]; norm_num
  · rw [Erdos634.Draft.FluxCWitness99.τ0, Erdos634.Draft.FluxCWitness99.τ1, model_dist8, m_d20]; norm_num

theorem target_angleAt8 (k : Fin 3) : D44s.target.angleAt k = targetTri.angleAt k := by
  show cornerAngle _ _ _ = cornerAngle _ _ _
  show cornerAngle (homothetyEquiv _ _ _ (targetTri.pts (k + 1))) (homothetyEquiv _ _ _ (targetTri.pts k)) (homothetyEquiv _ _ _ (targetTri.pts (k + 2))) = _
  exact Erdos634.Draft.ThmDRun.angle_homothety _ _ _ (by norm_num) _ _ _

theorem target_angle_lt_gamma8 (k : Fin 3) : D44s.target.angleAt k < gammaT 1 2 := by
  rw [target_angleAt8, gammaT_eq]
  have h3 := three_α_two_β
  have hα := alpha_pos
  have hab := alpha_lt_beta
  fin_cases k
  · show targetTri.angleAt 0 < _
    rw [t_angle0]; linarith
  · show targetTri.angleAt 1 < _
    rw [t_angle1]; linarith
  · show targetTri.angleAt 2 < _
    rw [t_angle2]; linarith

theorem hnoG8 : ∀ (t : Fin Tiling44.tiles.length) (i : Fin 3),
    (D44s.tile t).pts i ∈ Set.range D44s.target.pts → (D44s.tile t).localAngle ((D44s.tile t).pts i) ≠ gammaT 1 2 := by
  intro t i ⟨k, hk⟩
  rw [← hk]
  have := Erdos634.Geometry.Dissection.localAngle_le_corner D44s.toDissection t k
  have hlt := target_angle_lt_gamma8 k
  intro heq
  have h2 : D44s.target.angleAt k = cornerAngle (D44s.target.pts (k + 1)) (D44s.target.pts k) (D44s.target.pts (k + 2)) := rfl
  rw [← h2] at this
  rw [heq] at this
  exact absurd (this.trans_lt hlt) (lt_irrefl _)

/-! ## Negative control for Lemma 33: `1 <= n` removed (`n = 0`).  Apex of the scaled 44-tiling, tiles 42 and 41 -/

noncomputable def UB : Plane := mkPt 11 (3 * s15)
noncomputable def eB : Plane := mkPt (-(11 / 16)) (-(3 * s15 / 16))
noncomputable def jB : Plane := mkPt (-(1 / 4)) (-(s15 / 4))

theorem norm_eB : ‖eB‖ = 1 := by
  unfold eB; rw [norm_mk, show (-(11 / 16) : ℝ) ^ 2 + (-(3 * s15 / 16)) ^ 2 = 1 by have := s15_sq; nlinarith]; simp
theorem norm_jB : ‖jB‖ = 1 := by
  unfold jB; rw [norm_mk, show (-(1 / 4) : ℝ) ^ 2 + (-(s15 / 4)) ^ 2 = 1 by have := s15_sq; nlinarith]; simp

def j42 : Fin Tiling44.tiles.length := ⟨42, by decide⟩
def j41 : Fin Tiling44.tiles.length := ⟨41, by decide⟩

theorem u42_0 : (D44s.tile j42).pts 0 = mkPt (33 / 4) (9 * s15 / 4) := by
  rw [tile_pt8 j42 0 66 0 0 18 (by decide)]; apply s7_ext <;> simp [mkPt] <;> ring
theorem u42_1 : (D44s.tile j42).pts 1 = mkPt (41 / 4) (9 * s15 / 4) := by
  rw [tile_pt8 j42 1 82 0 0 18 (by decide)]; apply s7_ext <;> simp [mkPt] <;> ring
theorem u42_2 : (D44s.tile j42).pts 2 = UB := by
  rw [tile_pt8 j42 2 88 0 0 24 (by decide)]; apply s7_ext <;> simp [mkPt, UB] <;> ring
theorem u41_0 : (D44s.tile j41).pts 0 = mkPt 10 (2 * s15) := by
  rw [tile_pt8 j41 0 80 0 0 16 (by decide)]; apply s7_ext <;> simp [mkPt] <;> ring
theorem u41_1 : (D44s.tile j41).pts 1 = mkPt (47 / 4) (9 * s15 / 4) := by
  rw [tile_pt8 j41 1 94 0 0 18 (by decide)]; apply s7_ext <;> simp [mkPt] <;> ring
theorem u41_2 : (D44s.tile j41).pts 2 = UB := by
  rw [tile_pt8 j41 2 88 0 0 24 (by decide)]; apply s7_ext <;> simp [mkPt, UB] <;> ring

theorem hsideB : ∀ y ∈ D44s.target.carrier, 0 ≤ cross eB (y - UB) := by
  apply side_halfplane
  intro i
  have := s15_pos
  fin_cases i
  · show 0 ≤ cross eB (D44s.target.pts 0 - UB)
    rw [D44s_target0]; unfold cross eB UB; simp [mkPt] <;> nlinarith
  · show 0 ≤ cross eB (D44s.target.pts 1 - UB)
    rw [D44s_target1]; unfold cross eB UB; simp [mkPt] <;> nlinarith
  · show 0 ≤ cross eB (D44s.target.pts 2 - UB)
    rw [D44s_target2]; unfold cross eB UB; simp [mkPt] <;> nlinarith

theorem tile1B : Tile1 D44s (alphaT 1 2) (((2 : ℕ) : ℝ) ^ 2) (((2 : ℕ) : ℝ) ^ 2 - ((1 : ℕ) : ℝ) ^ 2) UB eB jB := by
  have := s15_pos
  refine ⟨?_, j42, ?_, ?_⟩
  · unfold cross eB jB; simp [mkPt]; nlinarith
  · have hc : UB + (((2 : ℕ) : ℝ) ^ 2) • eB = mkPt (33 / 4) (9 * s15 / 4) := by
      apply s7_ext <;> simp [UB, eB, mkPt] <;> norm_num <;> ring
    have hb : UB + ((((2 : ℕ) : ℝ) ^ 2 - ((1 : ℕ) : ℝ) ^ 2)) • jB = mkPt (41 / 4) (9 * s15 / 4) := by
      apply s7_ext <;> simp [UB, jB, mkPt] <;> norm_num <;> ring
    rw [hc, hb]
    exact ⟨2, 0, 1, by decide, by decide, by decide, u42_2, u42_0, u42_1⟩
  · rw [← u42_2, Tri.localAngle_vertex]
    show cornerAngle ((D44s.tile j42).pts (2 + 1)) ((D44s.tile j42).pts 2) ((D44s.tile j42).pts (2 + 2)) = _
    have e1 : (2 : Fin 3) + 1 = 0 := rfl
    have e2 : (2 : Fin 3) + 2 = 1 := rfl
    rw [e1, e2, u42_0, u42_1, u42_2]
    apply angle_dists
    · rw [dist_mk, show ((33 / 4 : ℝ) - 41 / 4) ^ 2 + (9 * s15 / 4 - 9 * s15 / 4) ^ 2 = 2 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    · unfold UB; rw [dist_mk, show ((33 / 4 : ℝ) - 11) ^ 2 + (9 * s15 / 4 - 3 * s15) ^ 2 = 4 ^ 2 by have := s15_sq; nlinarith]
      exact Real.sqrt_sq (by norm_num)
    · unfold UB; rw [dist_mk, show ((41 / 4 : ℝ) - 11) ^ 2 + (9 * s15 / 4 - 3 * s15) ^ 2 = 3 ^ 2 by have := s15_sq; nlinarith]
      exact Real.sqrt_sq (by norm_num)

theorem stopB : StoppedAt D44s (gammaT 1 2) (UB + (((0 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) ^ 2)) • eB) eB := by
  left
  refine ⟨2, ?_⟩
  rw [D44s_target2]; apply s7_ext <;> simp [UB, mkPt]

/-- **Negative control (`1 <= n` removed).** At the apex `U` of the scaled 44-tiling with `n = 0` (an empty run, `StoppedAt` because `U` is a target vertex): every other hypothesis of `PrintedL33` holds (sides,
irrationality, hnoG, unit vectors, `S` a side of `T`, `CRun` trivially, `n < k`, `Tile1` by tile 42), and the conclusion FAILS (tile 41 has a vertex at `U`, a side of length `c` along `j0`, third vertex on the other side).
So `1 <= n` cannot be dropped from Lemma 33. -/
theorem L33_control_n0 :
    Erdos634.Draft.FDBBaseBetaE1.HasSides D44s.model (((1:ℕ):ℝ) * ((2:ℕ):ℝ)) (((2:ℕ):ℝ) ^ 2 - ((1:ℕ):ℝ) ^ 2) (((2:ℕ):ℝ) ^ 2) ∧
    (¬ ∃ q : ℚ, alphaT 1 2 = (q : ℝ) * Real.pi) ∧
    (∀ t (i : Fin 3), (D44s.tile t).pts i ∈ Set.range D44s.target.pts → (D44s.tile t).localAngle ((D44s.tile t).pts i) ≠ gammaT 1 2) ∧
    ‖eB‖ = 1 ∧ ‖jB‖ = 1 ∧ (∀ y ∈ D44s.target.carrier, 0 ≤ cross eB (y - UB)) ∧ ¬ (1 ≤ 0) ∧
    CRun D44s (((2 : ℕ) : ℝ) ^ 2) UB eB 0 ∧ 0 < 2 ∧
    StoppedAt D44s (gammaT 1 2) (UB + (((0 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) ^ 2)) • eB) eB ∧
    Tile1 D44s (alphaT 1 2) (((2 : ℕ) : ℝ) ^ 2) (((2 : ℕ) : ℝ) ^ 2 - ((1 : ℕ) : ℝ) ^ 2) UB eB jB ∧
    ∃ (t0 : Fin Tiling44.tiles.length) (X Y : Plane) (d : ℝ), 0 < d ∧
      HasV D44s t0 UB X Y ∧ X = UB + d • jB ∧ 0 < cross jB (Y - UB) ∧
      (dist X UB = ((1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) ∨ dist X UB = ((2 : ℕ) : ℝ) ^ 2) := by
  have := s15_pos
  refine ⟨hasSides_model8, hirr, hnoG8, norm_eB, norm_jB, hsideB, by norm_num, ⟨fun _ => j42, fun i hi => absurd hi (Nat.not_lt_zero _)⟩,
    by norm_num, stopB, tile1B, j41, mkPt 10 (2 * s15), mkPt (47 / 4) (9 * s15 / 4), 4, by norm_num,
    ⟨2, 0, 1, by decide, by decide, by decide, u41_2, u41_0, u41_1⟩, ?_, ?_, Or.inr ?_⟩
  · apply s7_ext <;> simp [UB, jB, mkPt] <;> ring
  · unfold cross jB UB; simp [mkPt]; nlinarith
  · unfold UB; rw [dist_mk, show ((10 : ℝ) - 11) ^ 2 + (2 * s15 - 3 * s15) ^ 2 = 4 ^ 2 by have := s15_sq; nlinarith]
    rw [Real.sqrt_sq (by norm_num)]; norm_num

end Erdos634.Draft.BRPFW4S7

#print axioms Erdos634.Draft.BRPFW4S7.L33_control_n0
