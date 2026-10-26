import Mathlib
import Erdos634.Draft.BRPFW4S7Ctl2

/-!
# BRPF W4, S7 (module Ctl3): negative control for the hypothesis `Tile1` of printed Lemma 33

NOTE, UNAUDITED.  Credit: Beeson-Rosu (arXiv 2607.23453 v3, Section 11, Lemma 33), Beeson, Laczkovich, Bonfioli, Zhang, Paliy, Herdt.  Formalization debt, not progress on the /goal outcomes.
`L33_control_tile1`: at the apex of the scaled 99-tiling (tile 0, `e` along the side towards `(0,0)`, `j0 = (1,0)`, `n = 1`, stopped at the target vertex `(0,0)`) every hypothesis of `PrintedL33` holds except `Tile1`
(`e . j0 = -11/16 <> cos alpha = 7/8`, `not_tile1A`), and the conclusion fails (tile 43).  Also `tile_edge_mem`: every side of a tile of `D99s` has length 2, 3 or 4.
-/

open scoped Classical
namespace Erdos634.Draft.BRPFW4S7
open Erdos634.Geometry Erdos634.CertCoord Erdos634.Tiling99Bridge Erdos634.Z15Real Erdos634.Realizable
  Erdos634.Draft.FluxCWitness99 Erdos634.Draft.FluxGridWitness Erdos634.Draft.BRPFW4 Erdos634.Draft.SideRun Erdos634.Draft.SideRunG
set_option maxHeartbeats 800000
set_option maxRecDepth 8000

/-! ## Negative control for Lemma 33: `Tile1` removed (only `e . j0 = cos alpha` fails).  Tile 0 at the apex `U = (11/4, 3 sqrt 15 / 4)` of the scaled 99-tiling, `e` towards `(0,0)`, `j0 = (1,0)` -/

noncomputable def eA : Plane := mkPt (-(11 / 16)) (-(3 * s15 / 16))
noncomputable def UA : Plane := mkPt (11 / 4) (3 * s15 / 4)
noncomputable def jA : Plane := mkPt 1 0

theorem norm_eA : ‖eA‖ = 1 := by
  unfold eA; rw [norm_mk, show (-(11 / 16) : ℝ) ^ 2 + (-(3 * s15 / 16)) ^ 2 = 1 by have := s15_sq; nlinarith]; simp
theorem norm_jA : ‖jA‖ = 1 := by unfold jA; rw [norm_mk]; simp

def i0 : Fin Tiling99.tiles.length := ⟨0, by decide⟩
def i2 : Fin Tiling99.tiles.length := ⟨2, by decide⟩
def i43 : Fin Tiling99.tiles.length := ⟨43, by decide⟩

theorem t0_0 : (D99s.tile i0).pts 0 = mkPt 0 0 := by
  rw [tile_pt i0 0 0 0 0 0 (by decide)]; apply s7_ext <;> simp [mkPt]
theorem t0_1 : (D99s.tile i0).pts 1 = mkPt 2 0 := by
  rw [tile_pt i0 1 32 0 0 0 (by decide)]; apply s7_ext <;> simp [mkPt] <;> norm_num
theorem t0_2 : (D99s.tile i0).pts 2 = UA := by
  rw [tile_pt i0 2 44 0 0 12 (by decide)]; apply s7_ext <;> simp [mkPt, UA] <;> ring
theorem t43_0 : (D99s.tile i43).pts 0 = UA := by
  rw [tile_pt i43 0 44 0 0 12 (by decide)]; apply s7_ext <;> simp [mkPt, UA] <;> ring
theorem t43_1 : (D99s.tile i43).pts 1 = mkPt (19 / 4) (3 * s15 / 4) := by
  rw [tile_pt i43 1 76 0 0 12 (by decide)]; apply s7_ext <;> simp [mkPt] <;> ring
theorem t43_2 : (D99s.tile i43).pts 2 = mkPt (11 / 2) (3 * s15 / 2) := by
  rw [tile_pt i43 2 88 0 0 24 (by decide)]; apply s7_ext <;> simp [mkPt] <;> ring

theorem hsideA : ∀ y ∈ D99s.target.carrier, 0 ≤ cross eA (y - UA) := by
  apply side_halfplane
  intro i
  have := s15_pos
  fin_cases i
  · show 0 ≤ cross eA (D99s.target.pts 0 - UA)
    rw [D99s_target0]; unfold cross eA UA; simp [mkPt]; nlinarith
  · show 0 ≤ cross eA (D99s.target.pts 1 - UA)
    rw [D99s_target1]; unfold cross eA UA; simp [mkPt]; nlinarith
  · show 0 ≤ cross eA (D99s.target.pts 2 - UA)
    rw [D99s_target2]; unfold cross eA UA; simp [mkPt]; nlinarith

theorem crunA : CRun D99s (((2 : ℕ) : ℝ) ^ 2) UA eA 1 := by
  refine ⟨fun _ => i0, fun i hi => ?_⟩
  have : i = 0 := by omega
  subst this
  refine ⟨mkPt 2 0, ?_, ?_⟩
  · have hU : UA + ((((0 : ℕ) : ℝ)) * (((2 : ℕ) : ℝ) ^ 2)) • eA = UA := by
      apply s7_ext <;> simp [UA, eA, mkPt]
    have hV : UA + ((((0 : ℕ) : ℝ) + 1) * (((2 : ℕ) : ℝ) ^ 2)) • eA = mkPt 0 0 := by
      apply s7_ext <;> simp [UA, eA, mkPt] <;> norm_num <;> ring
    rw [hU, hV]
    exact ⟨2, 0, 1, by decide, by decide, by decide, t0_2, t0_0, t0_1⟩
  · have := s15_pos
    unfold cross eA UA; simp [mkPt]; nlinarith

theorem stopA : StoppedAt D99s (gammaT 1 2) (UA + (((1 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) ^ 2)) • eA) eA := by
  left
  refine ⟨0, ?_⟩
  rw [D99s_target0]; apply s7_ext <;> simp [UA, eA, mkPt] <;> norm_num <;> ring

theorem m99_d10 : dist (M99.pts 1) (M99.pts 0) = 32 := by rw [dist_comm]; exact m99_d01
theorem m99_d21 : dist (M99.pts 2) (M99.pts 1) = 48 := by rw [dist_comm]; exact m99_d12
theorem m99_d02 : dist (M99.pts 0) (M99.pts 2) = 64 := by rw [dist_comm]; exact m99_d20

theorem model_edge_mem (i i' : Fin 3) (h : i ≠ i') :
    dist (D99s.model.pts i) (D99s.model.pts i') = 2 ∨ dist (D99s.model.pts i) (D99s.model.pts i') = 3 ∨
      dist (D99s.model.pts i) (D99s.model.pts i') = 4 := by
  rw [model_dist]
  fin_cases i <;> fin_cases i' <;> simp at h ⊢
  all_goals first
    | (rw [m99_d01]; norm_num)
    | (rw [m99_d12]; norm_num)
    | (rw [m99_d20]; norm_num)
    | (rw [m99_d10]; norm_num)
    | (rw [m99_d21]; norm_num)
    | (rw [m99_d02]; norm_num)

theorem tile_edge_mem (t : Fin Tiling99.tiles.length) (p q : Fin 3) (h : p ≠ q) :
    dist ((D99s.tile t).pts p) ((D99s.tile t).pts q) = 2 ∨ dist ((D99s.tile t).pts p) ((D99s.tile t).pts q) = 3 ∨
      dist ((D99s.tile t).pts p) ((D99s.tile t).pts q) = 4 := by
  obtain ⟨i, i', hii, hd⟩ := Erdos634.Geometry.congruent_edge_lengths (D99s.tiles_congruent t).symm p q h
  rw [hd]
  exact model_edge_mem i i' hii

/-- `Tile1` FAILS for `(U, e, j0)` here, because `e . j0 = -11/16 <> 7/8 = cos alpha` (the triangle `U, U + 4 e, U + 3 j0` has third side `sqrt 41.5`, not a tile side). -/
theorem not_tile1A : ¬ Tile1 D99s (alphaT 1 2) (((2 : ℕ) : ℝ) ^ 2) (((2 : ℕ) : ℝ) ^ 2 - ((1 : ℕ) : ℝ) ^ 2) UA eA jA := by
  rintro ⟨-, t, ⟨k, m, j, hkm, hkj, hmj, hk, hm, hj⟩, -⟩
  have h := tile_edge_mem t m j hmj
  rw [hm, hj] at h
  have hd : dist (UA + (((2 : ℕ) : ℝ) ^ 2) • eA) (UA + ((((2 : ℕ) : ℝ) ^ 2 - ((1 : ℕ) : ℝ) ^ 2)) • jA) = Real.sqrt (83 / 2) := by
    have e1 : UA + (((2 : ℕ) : ℝ) ^ 2) • eA = mkPt 0 0 := by
      apply s7_ext <;> simp [UA, eA, mkPt] <;> norm_num <;> ring
    have e2 : UA + ((((2 : ℕ) : ℝ) ^ 2 - ((1 : ℕ) : ℝ) ^ 2)) • jA = mkPt (23 / 4) (3 * s15 / 4) := by
      apply s7_ext <;> simp [UA, jA, mkPt] <;> norm_num <;> ring
    rw [e1, e2, dist_mk]; congr 1
    have := s15_sq; nlinarith
  rw [hd] at h
  have hs : Real.sqrt (83 / 2) ^ 2 = 83 / 2 := Real.sq_sqrt (by norm_num)
  rcases h with h | h | h <;> rw [h] at hs <;> norm_num at hs

/-- **Negative control (`Tile1` removed).** In the real dissection `D99s`, at the apex `U` of the target with `e` along the target side towards `(0,0)` and `j0 = (1,0)`: sides, irrationality, hnoG, unit vectors,
`S` a side of `T`, `1 <= n`, `CRun`, `n < k`, `StoppedAt` (the run ends at the target vertex `(0,0)`) all hold, `Tile1` is FALSE, and the conclusion of `PrintedL33` FAILS (tile 43: vertex `U`, side of length `a` along `j0`,
third vertex on the other side).  So `Tile1` cannot be dropped from Lemma 33. -/
theorem L33_control_tile1 :
    Erdos634.Draft.FDBBaseBetaE1.HasSides D99s.model (((1:ℕ):ℝ) * ((2:ℕ):ℝ)) (((2:ℕ):ℝ) ^ 2 - ((1:ℕ):ℝ) ^ 2) (((2:ℕ):ℝ) ^ 2) ∧
    (¬ ∃ q : ℚ, alphaT 1 2 = (q : ℝ) * Real.pi) ∧
    (∀ t (i : Fin 3), (D99s.tile t).pts i ∈ Set.range D99s.target.pts → (D99s.tile t).localAngle ((D99s.tile t).pts i) ≠ gammaT 1 2) ∧
    ‖eA‖ = 1 ∧ ‖jA‖ = 1 ∧ (∀ y ∈ D99s.target.carrier, 0 ≤ cross eA (y - UA)) ∧ 1 ≤ 1 ∧ CRun D99s (((2 : ℕ) : ℝ) ^ 2) UA eA 1 ∧ 1 < 2 ∧
    StoppedAt D99s (gammaT 1 2) (UA + (((1 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) ^ 2)) • eA) eA ∧
    ¬ Tile1 D99s (alphaT 1 2) (((2 : ℕ) : ℝ) ^ 2) (((2 : ℕ) : ℝ) ^ 2 - ((1 : ℕ) : ℝ) ^ 2) UA eA jA ∧
    ∃ (t0 : Fin Tiling99.tiles.length) (X Y : Plane) (d : ℝ), 0 < d ∧
      HasV D99s t0 UA X Y ∧ X = UA + d • jA ∧ 0 < cross jA (Y - UA) ∧
      (dist X UA = ((1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) ∨ dist X UA = ((2 : ℕ) : ℝ) ^ 2) := by
  refine ⟨hasSides_model, hirr, hnoG, norm_eA, norm_jA, hsideA, le_refl 1, crunA, by norm_num, stopA, not_tile1A, ?_⟩
  refine ⟨i43, mkPt (19 / 4) (3 * s15 / 4), mkPt (11 / 2) (3 * s15 / 2), 2, by norm_num,
    ⟨0, 1, 2, by decide, by decide, by decide, t43_0, t43_1, t43_2⟩, ?_, ?_, Or.inl ?_⟩
  · apply s7_ext <;> simp [UA, jA, mkPt] <;> norm_num <;> ring
  · have := s15_pos; unfold cross jA UA; simp [mkPt]; nlinarith
  · show dist (mkPt (19 / 4) (3 * s15 / 4)) (mkPt (11 / 4) (3 * s15 / 4)) = _
    rw [dist_mk]
    rw [show ((19 / 4 : ℝ) - 11 / 4) ^ 2 + (3 * s15 / 4 - 3 * s15 / 4) ^ 2 = 2 ^ 2 by norm_num]
    rw [Real.sqrt_sq (by norm_num)]; norm_num

end Erdos634.Draft.BRPFW4S7

#print axioms Erdos634.Draft.BRPFW4S7.L33_control_tile1
