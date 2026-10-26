import Mathlib
import Erdos634.Draft.BRPFW4S7Ctl
import Erdos634.Draft.BRPFW4Bridge7

/-!
# BRPF W4, S7 (module Ctl2): negative controls for the hypotheses `n < k` (Lemma 33) and `S a side of T` + `n < k` (Lemma 32)

NOTE, UNAUDITED.  Credit: Beeson-Rosu (arXiv 2607.23453 v3, Section 11, Lemmas 32, 33), Beeson, Laczkovich, Bonfioli, Zhang, Paliy, Herdt.  Formalization debt, not progress on the /goal outcomes.

* `L33_control_nk`: in the 99-tiling scaled by 1/16 (`BRPFW4S7Wit.D99s`), `U = (25,0)`, the run of TWO `c` edges (tiles 17, 19) is stopped at the target vertex `(33,0)`; every hypothesis of `PrintedL33`
  holds except `n < k` (`n = 2 = k`), and the conclusion fails (tile 18).  So `n < k` cannot be dropped from Lemma 33.
* `L32_joint_control`: a real configuration of `D99s` (tiles 91, 74, 84, 88, in a frame rotated off the target sides) where `T(2,1)` occurs together with an `EastB` tile, i.e. the conclusion of `PrintedL32` FAILS, and
  every hypothesis holds except `S a side of T` and `n < k` (both violated).  Exact single-hypothesis controls do not exist in the corpus: a scan of the tilings 28, 44, 77, 84, 99 (`k = 2`) and 126 (`k = 3`) finds
  `Trap /\ EastB` only at this configuration and one more in the 99-tiling (tiles 96, ...), both with the line not a side of `T` and `n >= k`.  Controls for the remaining hypotheses of Lemma 32/33 (`StoppedAt`, `Tile1`,
  `S a side of T` alone) are NAMED BLOCKERS: for Lemma 33 `StoppedAt` is done in `BRPFW4S7Ctl.not_stopped_at_25`; for `S a side of T` alone and `Tile1` alone no real configuration with the conclusion failing and all other
  hypotheses true exists among the tilings scanned (scan over all runs with `alpha` at `U`, `c` edge on the line, `t0` present: every such run off a side is also unstopped).
-/

open scoped Classical
namespace Erdos634.Draft.BRPFW4S7
open Erdos634.Geometry Erdos634.CertCoord Erdos634.Tiling99Bridge Erdos634.Z15Real Erdos634.Realizable
  Erdos634.Draft.FluxCWitness99 Erdos634.Draft.FluxGridWitness Erdos634.Draft.BRPFW4 Erdos634.Draft.SideRun Erdos634.Draft.SideRunG
set_option maxHeartbeats 800000
set_option maxRecDepth 8000

/-! ## Negative control for Lemma 33: `n < k` removed (`U = (25,0)`, the two-edge run of tiles 17, 19 ends at the target vertex `(33,0)`) -/

theorem crun_n2 : CRun D99s (((2 : ℕ) : ℝ) ^ 2) (mkPt 25 0) eU 2 := by
  refine ⟨fun i => if i = 0 then i17 else i19, fun i hi => ?_⟩
  have := s15_pos
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · refine ⟨mkPt (25 + 21 / 8) (3 * s15 / 8), ?_, ?_⟩
    · simp only [if_true]
      have hU : mkPt 25 0 + ((((0 : ℕ) : ℝ)) * (((2 : ℕ) : ℝ) ^ 2)) • eU = (D99s.tile i17).pts 0 := by
        rw [t17_0]; apply s7_ext <;> simp [eU, mkPt]
      have hV : mkPt 25 0 + ((((0 : ℕ) : ℝ) + 1) * (((2 : ℕ) : ℝ) ^ 2)) • eU = (D99s.tile i17).pts 1 := by
        rw [t17_1]; apply s7_ext <;> simp [eU, mkPt] <;> norm_num
      rw [hU, hV, ← t17_2]; exact ⟨0, 1, 2, by decide, by decide, by decide, rfl, rfl, rfl⟩
    · unfold cross eU; simp [mkPt]; positivity
  · refine ⟨mkPt (29 + 21 / 8) (3 * s15 / 8), ?_, ?_⟩
    · simp only [show (1 : ℕ) ≠ 0 by norm_num, if_false]
      have hU : mkPt 25 0 + ((((1 : ℕ) : ℝ)) * (((2 : ℕ) : ℝ) ^ 2)) • eU = (D99s.tile i19).pts 0 := by
        rw [t19_0]; apply s7_ext <;> simp [eU, mkPt] <;> norm_num
      have hV : mkPt 25 0 + ((((1 : ℕ) : ℝ) + 1) * (((2 : ℕ) : ℝ) ^ 2)) • eU = (D99s.tile i19).pts 1 := by
        rw [t19_1]; apply s7_ext <;> simp [eU, mkPt] <;> norm_num
      rw [hU, hV, ← t19_2]; exact ⟨0, 1, 2, by decide, by decide, by decide, rfl, rfl, rfl⟩
    · unfold cross eU; simp [mkPt]; positivity

theorem stop_n2 : StoppedAt D99s (gammaT 1 2) (mkPt 25 0 + (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) ^ 2)) • eU) eU := by
  left
  refine ⟨1, ?_⟩
  rw [D99s_target1]; apply s7_ext <;> simp [eU, mkPt] <;> norm_num

/-- **Negative control (`n < k` removed).** At `U = (25, 0)` with the full run `n = 2 = k`: every other hypothesis of `PrintedL33` holds (sides, irrationality, hnoG, unit vectors, `S` a side of `T`, `1 <= n`, `CRun`, `StoppedAt`
at the target vertex `(33,0)`, `Tile1`), `n < k` is FALSE, and the conclusion fails (tile 18).  So `n < k` cannot be dropped from Lemma 33. -/
theorem L33_control_nk :
    Erdos634.Draft.FDBBaseBetaE1.HasSides D99s.model (((1:ℕ):ℝ) * ((2:ℕ):ℝ)) (((2:ℕ):ℝ) ^ 2 - ((1:ℕ):ℝ) ^ 2) (((2:ℕ):ℝ) ^ 2) ∧
    (¬ ∃ q : ℚ, alphaT 1 2 = (q : ℝ) * Real.pi) ∧
    (∀ t (i : Fin 3), (D99s.tile t).pts i ∈ Set.range D99s.target.pts → (D99s.tile t).localAngle ((D99s.tile t).pts i) ≠ gammaT 1 2) ∧
    ‖eU‖ = 1 ∧ ‖jU‖ = 1 ∧
    (∀ y ∈ D99s.target.carrier, 0 ≤ cross eU (y - mkPt 25 0)) ∧ 1 ≤ 2 ∧ CRun D99s (((2 : ℕ) : ℝ) ^ 2) (mkPt 25 0) eU 2 ∧
    StoppedAt D99s (gammaT 1 2) (mkPt 25 0 + (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) ^ 2)) • eU) eU ∧
    Tile1 D99s (alphaT 1 2) (((2 : ℕ) : ℝ) ^ 2) (((2 : ℕ) : ℝ) ^ 2 - ((1 : ℕ) : ℝ) ^ 2) (mkPt 25 0) eU jU ∧
    ¬ (2 < 2) ∧
    ∃ (t0 : Fin Tiling99.tiles.length) (X Y : Plane) (d : ℝ), 0 < d ∧
      HasV D99s t0 (mkPt 25 0) X Y ∧ X = mkPt 25 0 + d • jU ∧ 0 < cross jU (Y - mkPt 25 0) ∧
      (dist X (mkPt 25 0) = ((1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) ∨ dist X (mkPt 25 0) = ((2 : ℕ) : ℝ) ^ 2) :=
  ⟨hasSides_model, hirr, hnoG, norm_eU, norm_jU, hside 25, by norm_num, crun_n2, stop_n2, gen_tile1 t17_0 t17_1 t17_2,
    by norm_num, L33_conclusion_fails_at_25⟩

/-! ## Joint negative control for Lemma 32 (rotated frame of the 99-tiling: tiles 91, 74, 84, 88) -/

noncomputable def eC : Plane := mkPt (1 / 4) (-(s15 / 4))
noncomputable def jC : Plane := mkPt (11 / 16) (-(3 * s15 / 16))
noncomputable def UCp : Plane := mkPt (297 / 16) (63 * s15 / 16)

theorem norm_eC : ‖eC‖ = 1 := by
  unfold eC; rw [norm_mk, show (1 / 4 : ℝ) ^ 2 + (-(s15 / 4)) ^ 2 = 1 by have := s15_sq; nlinarith]; simp
theorem norm_jC : ‖jC‖ = 1 := by
  unfold jC; rw [norm_mk, show (11 / 16 : ℝ) ^ 2 + (-(3 * s15 / 16)) ^ 2 = 1 by have := s15_sq; nlinarith]; simp

theorem cross_eC_jC : 0 < cross eC jC := by
  unfold cross eC jC; simp [mkPt]; have := s15_pos; nlinarith

theorem xlC_eq (i j : ℝ) : xl UCp eC jC (((2 : ℕ) : ℝ) ^ 2) (((2 : ℕ) : ℝ) ^ 2 - ((1 : ℕ) : ℝ) ^ 2) i j
    = mkPt (297 / 16 + i + 33 * j / 16) (63 * s15 / 16 - i * s15 - 9 * j * s15 / 16) := by
  unfold xl; apply s7_ext <;> simp [UCp, eC, jC, mkPt] <;> norm_num <;> ring

def i91 : Fin Tiling99.tiles.length := ⟨91, by decide⟩
def i74 : Fin Tiling99.tiles.length := ⟨74, by decide⟩
def i84 : Fin Tiling99.tiles.length := ⟨84, by decide⟩
def i88 : Fin Tiling99.tiles.length := ⟨88, by decide⟩

theorem t91_0 : (D99s.tile i91).pts 0 = mkPt (313 / 16) (47 * s15 / 16) := by
  rw [tile_pt i91 0 313 0 0 47 (by decide)]; apply s7_ext <;> simp [mkPt]
theorem t91_1 : (D99s.tile i91).pts 1 = mkPt (330 / 16) (54 * s15 / 16) := by
  rw [tile_pt i91 1 330 0 0 54 (by decide)]; apply s7_ext <;> simp [mkPt]
theorem t91_2 : (D99s.tile i91).pts 2 = UCp := by
  rw [tile_pt i91 2 297 0 0 63 (by decide)]; apply s7_ext <;> simp [mkPt, UCp]
theorem t74_0 : (D99s.tile i74).pts 0 = mkPt (329 / 16) (31 * s15 / 16) := by
  rw [tile_pt i74 0 329 0 0 31 (by decide)]; apply s7_ext <;> simp [mkPt]
theorem t74_1 : (D99s.tile i74).pts 1 = mkPt (346 / 16) (38 * s15 / 16) := by
  rw [tile_pt i74 1 346 0 0 38 (by decide)]; apply s7_ext <;> simp [mkPt]
theorem t74_2 : (D99s.tile i74).pts 2 = mkPt (313 / 16) (47 * s15 / 16) := by
  rw [tile_pt i74 2 313 0 0 47 (by decide)]; apply s7_ext <;> simp [mkPt]
theorem t84_0 : (D99s.tile i84).pts 0 = mkPt (346 / 16) (38 * s15 / 16) := by
  rw [tile_pt i84 0 346 0 0 38 (by decide)]; apply s7_ext <;> simp [mkPt]
theorem t84_1 : (D99s.tile i84).pts 1 = mkPt (330 / 16) (54 * s15 / 16) := by
  rw [tile_pt i84 1 330 0 0 54 (by decide)]; apply s7_ext <;> simp [mkPt]
theorem t84_2 : (D99s.tile i84).pts 2 = mkPt (313 / 16) (47 * s15 / 16) := by
  rw [tile_pt i84 2 313 0 0 47 (by decide)]; apply s7_ext <;> simp [mkPt]
theorem t88_0 : (D99s.tile i88).pts 0 = mkPt (342 / 16) (42 * s15 / 16) := by
  rw [tile_pt i88 0 342 0 0 42 (by decide)]; apply s7_ext <;> simp [mkPt]
theorem t88_1 : (D99s.tile i88).pts 1 = mkPt (374 / 16) (42 * s15 / 16) := by
  rw [tile_pt i88 1 374 0 0 42 (by decide)]; apply s7_ext <;> simp [mkPt]
theorem t88_2 : (D99s.tile i88).pts 2 = mkPt (330 / 16) (54 * s15 / 16) := by
  rw [tile_pt i88 2 330 0 0 54 (by decide)]; apply s7_ext <;> simp [mkPt]

theorem angle_dists (P0 P1 P2 : Plane) (h12 : dist P1 P2 = 2) (h10 : dist P1 P0 = 4) (h20 : dist P2 P0 = 3) :
    cornerAngle P1 P0 P2 = alphaT 1 2 := by
  have h := EuclideanGeometry.law_cos P1 P0 P2
  rw [h12, h10, h20] at h
  have hc : Real.cos (cornerAngle P1 P0 P2) = 7 / 8 := by unfold cornerAngle; nlinarith
  exact Real.injOn_cos (cornerAngle_mem _ _ _) alphaT_mem (hc.trans cos_alphaT.symm)

theorem angle91 : (D99s.tile i91).localAngle UCp = alphaT 1 2 := by
  rw [← t91_2, Tri.localAngle_vertex]
  show cornerAngle ((D99s.tile i91).pts (2 + 1)) ((D99s.tile i91).pts 2) ((D99s.tile i91).pts (2 + 2)) = _
  have e1 : (2 : Fin 3) + 1 = 0 := rfl
  have e2 : (2 : Fin 3) + 2 = 1 := rfl
  rw [e1, e2, t91_0, t91_1, t91_2]
  apply angle_dists
  · rw [dist_mk, show ((313 / 16 : ℝ) - 330 / 16) ^ 2 + (47 * s15 / 16 - 54 * s15 / 16) ^ 2 = 2 ^ 2 by have := s15_sq; nlinarith]
    exact Real.sqrt_sq (by norm_num)
  · unfold UCp; rw [dist_mk, show ((313 / 16 : ℝ) - 297 / 16) ^ 2 + (47 * s15 / 16 - 63 * s15 / 16) ^ 2 = 4 ^ 2 by have := s15_sq; nlinarith]
    exact Real.sqrt_sq (by norm_num)
  · unfold UCp; rw [dist_mk, show ((330 / 16 : ℝ) - 297 / 16) ^ 2 + (54 * s15 / 16 - 63 * s15 / 16) ^ 2 = 3 ^ 2 by have := s15_sq; nlinarith]
    exact Real.sqrt_sq (by norm_num)

theorem crunC : CRun D99s (((2 : ℕ) : ℝ) ^ 2) UCp eC 2 := by
  refine ⟨fun i => if i = 0 then i91 else i74, fun i hi => ?_⟩
  have := s15_pos
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · refine ⟨mkPt (330 / 16) (54 * s15 / 16), ?_, ?_⟩
    · simp only [if_true]
      have hV : UCp + ((((0 : ℕ) : ℝ) + 1) * (((2 : ℕ) : ℝ) ^ 2)) • eC = mkPt (313 / 16) (47 * s15 / 16) := by
        apply s7_ext <;> simp [UCp, eC, mkPt] <;> norm_num <;> ring
      have hU : UCp + ((((0 : ℕ) : ℝ)) * (((2 : ℕ) : ℝ) ^ 2)) • eC = UCp := by
        apply s7_ext <;> simp [UCp, eC, mkPt]
      rw [hU, hV]
      exact ⟨2, 0, 1, by decide, by decide, by decide, t91_2, t91_0, t91_1⟩
    · unfold cross eC UCp; simp [mkPt]; nlinarith
  · refine ⟨mkPt (346 / 16) (38 * s15 / 16), ?_, ?_⟩
    · simp only [show (1 : ℕ) ≠ 0 by norm_num, if_false]
      have hU : UCp + ((((1 : ℕ) : ℝ)) * (((2 : ℕ) : ℝ) ^ 2)) • eC = mkPt (313 / 16) (47 * s15 / 16) := by
        apply s7_ext <;> simp [UCp, eC, mkPt] <;> norm_num <;> ring
      have hV : UCp + ((((1 : ℕ) : ℝ) + 1) * (((2 : ℕ) : ℝ) ^ 2)) • eC = mkPt (329 / 16) (31 * s15 / 16) := by
        apply s7_ext <;> simp [UCp, eC, mkPt] <;> norm_num <;> ring
      rw [hU, hV]
      exact ⟨2, 0, 1, by decide, by decide, by decide, t74_2, t74_0, t74_1⟩
    · unfold cross eC UCp; simp [mkPt]; nlinarith

theorem tile1C : Tile1 D99s (alphaT 1 2) (((2 : ℕ) : ℝ) ^ 2) (((2 : ℕ) : ℝ) ^ 2 - ((1 : ℕ) : ℝ) ^ 2) UCp eC jC := by
  refine ⟨cross_eC_jC, i91, ?_, angle91⟩
  have hc : UCp + (((2 : ℕ) : ℝ) ^ 2) • eC = mkPt (313 / 16) (47 * s15 / 16) := by
    apply s7_ext <;> simp [UCp, eC, mkPt] <;> norm_num <;> ring
  have hb : UCp + ((((2 : ℕ) : ℝ) ^ 2 - ((1 : ℕ) : ℝ) ^ 2)) • jC = mkPt (330 / 16) (54 * s15 / 16) := by
    apply s7_ext <;> simp [UCp, jC, mkPt] <;> norm_num <;> ring
  rw [hc, hb]
  exact ⟨2, 0, 1, by decide, by decide, by decide, t91_2, t91_0, t91_1⟩

theorem trapC : Trap D99s UCp eC jC (((2 : ℕ) : ℝ) ^ 2) (((2 : ℕ) : ℝ) ^ 2 - ((1 : ℕ) : ℝ) ^ 2) 2 1 := by
  refine ⟨fun i j hj hij => ?_, fun i j hj hij => ?_⟩
  · have hj0 : j = 0 := by omega
    subst hj0
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · refine ⟨i91, ?_⟩
      simp only [xlC_eq]
      rw [show mkPt (297 / 16 + ((0:ℕ):ℝ) + 33 * ((0:ℕ):ℝ) / 16) (63 * s15 / 16 - ((0:ℕ):ℝ) * s15 - 9 * ((0:ℕ):ℝ) * s15 / 16) = UCp by
            apply s7_ext <;> simp [UCp, mkPt],
        show mkPt (297 / 16 + (((0:ℕ):ℝ) + 1) + 33 * ((0:ℕ):ℝ) / 16) (63 * s15 / 16 - (((0:ℕ):ℝ) + 1) * s15 - 9 * ((0:ℕ):ℝ) * s15 / 16) = mkPt (313 / 16) (47 * s15 / 16) by
            apply s7_ext <;> simp [mkPt] <;> ring,
        show mkPt (297 / 16 + ((0:ℕ):ℝ) + 33 * (((0:ℕ):ℝ) + 1) / 16) (63 * s15 / 16 - ((0:ℕ):ℝ) * s15 - 9 * (((0:ℕ):ℝ) + 1) * s15 / 16) = mkPt (330 / 16) (54 * s15 / 16) by
            apply s7_ext <;> simp [mkPt] <;> ring]
      exact ⟨2, 0, 1, by decide, by decide, by decide, t91_2, t91_0, t91_1⟩
    · refine ⟨i74, ?_⟩
      simp only [xlC_eq]
      rw [show mkPt (297 / 16 + ((1:ℕ):ℝ) + 33 * ((0:ℕ):ℝ) / 16) (63 * s15 / 16 - ((1:ℕ):ℝ) * s15 - 9 * ((0:ℕ):ℝ) * s15 / 16) = mkPt (313 / 16) (47 * s15 / 16) by
            apply s7_ext <;> simp [mkPt] <;> ring,
        show mkPt (297 / 16 + (((1:ℕ):ℝ) + 1) + 33 * ((0:ℕ):ℝ) / 16) (63 * s15 / 16 - (((1:ℕ):ℝ) + 1) * s15 - 9 * ((0:ℕ):ℝ) * s15 / 16) = mkPt (329 / 16) (31 * s15 / 16) by
            apply s7_ext <;> simp [mkPt] <;> ring,
        show mkPt (297 / 16 + ((1:ℕ):ℝ) + 33 * (((0:ℕ):ℝ) + 1) / 16) (63 * s15 / 16 - ((1:ℕ):ℝ) * s15 - 9 * (((0:ℕ):ℝ) + 1) * s15 / 16) = mkPt (346 / 16) (38 * s15 / 16) by
            apply s7_ext <;> simp [mkPt] <;> ring]
      exact ⟨2, 0, 1, by decide, by decide, by decide, t74_2, t74_0, t74_1⟩
  · have hj0 : j = 0 := by omega
    have hi0 : i = 0 := by omega
    subst hj0; subst hi0
    refine ⟨i84, ?_⟩
    simp only [xlC_eq]
    rw [show mkPt (297 / 16 + (((0:ℕ):ℝ) + 1) + 33 * ((0:ℕ):ℝ) / 16) (63 * s15 / 16 - (((0:ℕ):ℝ) + 1) * s15 - 9 * ((0:ℕ):ℝ) * s15 / 16) = mkPt (313 / 16) (47 * s15 / 16) by
          apply s7_ext <;> simp [mkPt] <;> ring,
      show mkPt (297 / 16 + ((0:ℕ):ℝ) + 33 * (((0:ℕ):ℝ) + 1) / 16) (63 * s15 / 16 - ((0:ℕ):ℝ) * s15 - 9 * (((0:ℕ):ℝ) + 1) * s15 / 16) = mkPt (330 / 16) (54 * s15 / 16) by
          apply s7_ext <;> simp [mkPt] <;> ring,
      show mkPt (297 / 16 + (((0:ℕ):ℝ) + 1) + 33 * (((0:ℕ):ℝ) + 1) / 16) (63 * s15 / 16 - (((0:ℕ):ℝ) + 1) * s15 - 9 * (((0:ℕ):ℝ) + 1) * s15 / 16) = mkPt (346 / 16) (38 * s15 / 16) by
          apply s7_ext <;> simp [mkPt] <;> ring]
    exact ⟨2, 1, 0, by decide, by decide, by decide, t84_2, t84_1, t84_0⟩

theorem eastBC : ∃ i0 : ℕ, i0 < 2 - 1 ∧ EastB D99s UCp eC jC (((2 : ℕ) : ℝ) ^ 2) (((2 : ℕ) : ℝ) ^ 2 - ((1 : ℕ) : ℝ) ^ 2) 1 i0 := by
  refine ⟨0, by norm_num, i88, mkPt (374 / 16) (42 * s15 / 16), ?_, ?_⟩
  · have hP : xl UCp eC jC (((2 : ℕ) : ℝ) ^ 2) (((2 : ℕ) : ℝ) ^ 2 - ((1 : ℕ) : ℝ) ^ 2) ((0 : ℕ) : ℝ) ((1 : ℕ) : ℝ) = mkPt (330 / 16) (54 * s15 / 16) := by
      rw [xlC_eq]; apply s7_ext <;> simp [mkPt] <;> ring
    have hQ : mkPt (330 / 16) (54 * s15 / 16) + (((2 : ℕ) : ℝ) ^ 2 - ((1 : ℕ) : ℝ) ^ 2) • eC = mkPt (342 / 16) (42 * s15 / 16) := by
      apply s7_ext <;> simp [eC, mkPt] <;> norm_num <;> ring
    rw [hP]
    have hb : ((2 : ℕ) : ℝ) ^ 2 - ((1 : ℕ) : ℝ) ^ 2 = 3 := by norm_num
    rw [hb] at hQ ⊢
    rw [hQ]
    exact ⟨2, 0, 1, by decide, by decide, by decide, t88_2, t88_0, t88_1⟩
  · have hP : xl UCp eC jC (((2 : ℕ) : ℝ) ^ 2) (((2 : ℕ) : ℝ) ^ 2 - ((1 : ℕ) : ℝ) ^ 2) ((0 : ℕ) : ℝ) ((1 : ℕ) : ℝ) = mkPt (330 / 16) (54 * s15 / 16) := by
      rw [xlC_eq]; apply s7_ext <;> simp [mkPt] <;> ring
    rw [hP]; have := s15_pos
    unfold cross eC; simp [mkPt]; nlinarith

theorem not_side_C : ¬ ∀ y ∈ D99s.target.carrier, 0 ≤ cross eC (y - UCp) := by
  intro h
  have hm : D99s.target.pts 0 ∈ D99s.target.carrier := subset_convexHull ℝ _ ⟨0, rfl⟩
  have := h _ hm
  rw [D99s_target0] at this
  have := s15_pos
  unfold cross eC UCp at *; simp [mkPt] at *; nlinarith

/-- **Joint negative control for Lemma 32.** In the real dissection `D99s`, along the line `U = (297/16, 63 sqrt 15 / 16)`, `e = (1/4, -sqrt 15/4)` (NOT a side of `T`, and a run of `n = 2 = k` edges, so BOTH
`S a side of T` and `n < k` fail), every other hypothesis holds (sides, irrationality, hnoG, unit vectors, `1 <= n`, `CRun`, `Tile1`, `1 <= r < s <= n` with `r = 1`, `s = 2`) and the CONCLUSION fails:
the trapezoid `T(2,1)` occurs together with an `EastB` tile (tile 88).  So `S a side of T` and `n < k` cannot BOTH be dropped from Lemma 32.  A control violating exactly one of them does not exist in the
corpus (scan of the tilings 28, 44, 77, 84, 99, 126: the only `Trap /\ EastB` configurations are this one and a second one in the 99-tiling, both off a side and with `n >= k`). -/
theorem L32_joint_control :
    Erdos634.Draft.FDBBaseBetaE1.HasSides D99s.model (((1:ℕ):ℝ) * ((2:ℕ):ℝ)) (((2:ℕ):ℝ) ^ 2 - ((1:ℕ):ℝ) ^ 2) (((2:ℕ):ℝ) ^ 2) ∧
    (¬ ∃ q : ℚ, alphaT 1 2 = (q : ℝ) * Real.pi) ∧
    (∀ t (i : Fin 3), (D99s.tile t).pts i ∈ Set.range D99s.target.pts → (D99s.tile t).localAngle ((D99s.tile t).pts i) ≠ gammaT 1 2) ∧
    ‖eC‖ = 1 ∧ ‖jC‖ = 1 ∧ 1 ≤ 2 ∧ CRun D99s (((2 : ℕ) : ℝ) ^ 2) UCp eC 2 ∧
    Tile1 D99s (alphaT 1 2) (((2 : ℕ) : ℝ) ^ 2) (((2 : ℕ) : ℝ) ^ 2 - ((1 : ℕ) : ℝ) ^ 2) UCp eC jC ∧ 1 ≤ 1 ∧ 1 < 2 ∧ 2 ≤ 2 ∧
    (¬ ∀ y ∈ D99s.target.carrier, 0 ≤ cross eC (y - UCp)) ∧ ¬ (2 < 2) ∧
    (Trap D99s UCp eC jC (((2 : ℕ) : ℝ) ^ 2) (((2 : ℕ) : ℝ) ^ 2 - ((1 : ℕ) : ℝ) ^ 2) 2 1 ∧
      ∃ i0 : ℕ, i0 < 2 - 1 ∧ EastB D99s UCp eC jC (((2 : ℕ) : ℝ) ^ 2) (((2 : ℕ) : ℝ) ^ 2 - ((1 : ℕ) : ℝ) ^ 2) 1 i0) :=
  ⟨hasSides_model, hirr, hnoG, norm_eC, norm_jC, by norm_num, crunC, tile1C, by norm_num, by norm_num, by norm_num, not_side_C,
    by norm_num, trapC, eastBC⟩

end Erdos634.Draft.BRPFW4S7


#print axioms Erdos634.Draft.BRPFW4S7.L33_control_nk
#print axioms Erdos634.Draft.BRPFW4S7.L32_joint_control
