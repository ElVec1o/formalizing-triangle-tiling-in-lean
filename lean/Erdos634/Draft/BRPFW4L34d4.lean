import Mathlib
import Erdos634.Draft.BRPFW4L34d3

/-!
Credit: Michael Beeson and Rosu (Lemma 34), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
# BRPF W4, Lemma 34 witnesses d4: the conclusion on the `k = 3` instance, `PrintedL34` applied, and a negative control for `L34EndW`  (NOTE/UNAUDITED)
* `run3_126`, `L34_conclusion_126`: tiles 103, 114, 121 are three consecutive `c` edges on `S = [V1, V2]` (positions `45, 54, 63, 72`): the conclusion of `PrintedL34` holds with `n = 3 = k` (tight).
* `L34_witness_126`: all hypotheses (`L34Hyp`, `L34EndW`, `L34EndE`) and the conclusion hold on the real `k = 3` dissection `D126s`.  `L34_applied_126`: `printedL34_of_case3` applied.
* `endW_fails_base_126`: NEGATIVE CONTROL.  On the base `[V0, V1]` of the same dissection all other hypotheses hold but `L34EndW` FAILS: tile 0 has its alpha angle at `V0` and its `c` edge on the base, and no tile has an `a` or `c` edge on the ray along its `b` edge
  (tile 1 has its `b` edge there).  So the end hypothesis is not vacuous in general; (the base still carries a run of 5 `c` edges, so the conclusion is not refuted: Lemma 34 gives no information there).
-/

open scoped Classical
open Erdos634.Geometry Erdos634.CertCoord Erdos634.R126TilingBridge Erdos634.Z2Real Erdos634.Realizable
  Erdos634.Draft.SideRun Erdos634.Draft.BRPFW4S7 Erdos634.Draft.BRPFW4S7K3

set_option maxHeartbeats 800000
set_option maxRecDepth 8000

namespace Erdos634.Draft.BRPFW4

def i103 : Fin R126Tiling.tiles.length := ⟨103, by decide⟩
def i114 : Fin R126Tiling.tiles.length := ⟨114, by decide⟩
def i121 : Fin R126Tiling.tiles.length := ⟨121, by decide⟩

theorem t103_0 : (D126s.tile i103).pts 0 = mkPt 30 (30 * s2) := by
  rw [tile_pt126 i103 0 2430 0 0 2430 (by decide)]; apply s7_ext <;> simp [mkPt] <;> (try norm_num) <;> (try ring)
theorem t103_1 : (D126s.tile i103).pts 1 = mkPt 27 (36 * s2) := by
  rw [tile_pt126 i103 1 2187 0 0 2916 (by decide)]; apply s7_ext <;> simp [mkPt] <;> (try norm_num) <;> (try ring)
theorem t103_2 : (D126s.tile i103).pts 2 = mkPt (2085 / 81) (2580 * s2 / 81) := by
  rw [tile_pt126 i103 2 2085 0 0 2580 (by decide)]; apply s7_ext <;> simp [mkPt]
theorem t114_0 : (D126s.tile i114).pts 0 = mkPt 27 (36 * s2) := by
  rw [tile_pt126 i114 0 2187 0 0 2916 (by decide)]; apply s7_ext <;> simp [mkPt] <;> (try norm_num) <;> (try ring)
theorem t114_1 : (D126s.tile i114).pts 1 = mkPt 24 (42 * s2) := by
  rw [tile_pt126 i114 1 1944 0 0 3402 (by decide)]; apply s7_ext <;> simp [mkPt] <;> (try norm_num) <;> (try ring)
theorem t114_2 : (D126s.tile i114).pts 2 = mkPt (1842 / 81) (3066 * s2 / 81) := by
  rw [tile_pt126 i114 2 1842 0 0 3066 (by decide)]; apply s7_ext <;> simp [mkPt]
theorem t121_0 : (D126s.tile i121).pts 0 = mkPt 24 (42 * s2) := by
  rw [tile_pt126 i121 0 1944 0 0 3402 (by decide)]; apply s7_ext <;> simp [mkPt] <;> (try norm_num) <;> (try ring)
theorem t121_1 : (D126s.tile i121).pts 1 = mkPt 21 (48 * s2) := by
  rw [tile_pt126 i121 1 1701 0 0 3888 (by decide)]; apply s7_ext <;> simp [mkPt] <;> (try norm_num) <;> (try ring)
theorem t121_2 : (D126s.tile i121).pts 2 = mkPt (1599 / 81) (3552 * s2 / 81) := by
  rw [tile_pt126 i121 2 1599 0 0 3552 (by decide)]; apply s7_ext <;> simp [mkPt]

theorem run3_126 : CRunT D126s (((3 : ℕ) : ℝ) ^ 2) (mkPt 45 0 + (45 : ℝ) • eB) eB 3
    (fun i => if i = 0 then i103 else if i = 1 then i114 else i121) := by
  have hs := s2_pos
  intro i hi
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hU : mkPt 45 0 + (45 : ℝ) • eB = mkPt 30 (30 * s2) := by apply s7_ext <;> simp [eB, mkPt] <;> ring
  rcases hi' with rfl | rfl | rfl
  · refine ⟨mkPt (2085 / 81) (2580 * s2 / 81), ?_, ?_⟩
    · have e1 : mkPt 45 0 + (45 : ℝ) • eB + ((((0 : ℕ) : ℝ)) * (((3 : ℕ) : ℝ) ^ 2)) • eB = (D126s.tile i103).pts 0 := by
        rw [t103_0]; apply s7_ext <;> simp [eB, mkPt] <;> ring
      have e2 : mkPt 45 0 + (45 : ℝ) • eB + ((((0 : ℕ) : ℝ) + 1) * (((3 : ℕ) : ℝ) ^ 2)) • eB = (D126s.tile i103).pts 1 := by
        rw [t103_1]; apply s7_ext <;> simp [eB, mkPt] <;> norm_num <;> ring
      simp only [if_true]
      rw [e1, e2, ← t103_2]; exact hasV_tile rfl rfl rfl
    · rw [hU, cross_eB]; simp [mkPt]; nlinarith [s2_sq]
  · refine ⟨mkPt (1842 / 81) (3066 * s2 / 81), ?_, ?_⟩
    · have e1 : mkPt 45 0 + (45 : ℝ) • eB + ((((1 : ℕ) : ℝ)) * (((3 : ℕ) : ℝ) ^ 2)) • eB = (D126s.tile i114).pts 0 := by
        rw [t114_0]; apply s7_ext <;> simp [eB, mkPt] <;> norm_num <;> ring
      have e2 : mkPt 45 0 + (45 : ℝ) • eB + ((((1 : ℕ) : ℝ) + 1) * (((3 : ℕ) : ℝ) ^ 2)) • eB = (D126s.tile i114).pts 1 := by
        rw [t114_1]; apply s7_ext <;> simp [eB, mkPt] <;> norm_num <;> ring
      simp only [one_ne_zero, if_false, if_true]
      rw [e1, e2, ← t114_2]; exact hasV_tile rfl rfl rfl
    · rw [hU, cross_eB]; simp [mkPt]; nlinarith [s2_sq]
  · refine ⟨mkPt (1599 / 81) (3552 * s2 / 81), ?_, ?_⟩
    · have e1 : mkPt 45 0 + (45 : ℝ) • eB + ((((2 : ℕ) : ℝ)) * (((3 : ℕ) : ℝ) ^ 2)) • eB = (D126s.tile i121).pts 0 := by
        rw [t121_0]; apply s7_ext <;> simp [eB, mkPt] <;> norm_num <;> ring
      have e2 : mkPt 45 0 + (45 : ℝ) • eB + ((((2 : ℕ) : ℝ) + 1) * (((3 : ℕ) : ℝ) ^ 2)) • eB = (D126s.tile i121).pts 1 := by
        rw [t121_1]; apply s7_ext <;> simp [eB, mkPt] <;> norm_num <;> ring
      simp only [show (2 : ℕ) ≠ 0 by norm_num, show (2 : ℕ) ≠ 1 by norm_num, if_false]
      rw [e1, e2, ← t121_2]; exact hasV_tile rfl rfl rfl
    · rw [hU, cross_eB]; simp [mkPt]; nlinarith [s2_sq]

theorem L34_conclusion_126 : ∃ (u : ℝ) (n : ℕ), 0 ≤ u ∧ u + (n : ℝ) * ((3 : ℕ) : ℝ) ^ 2 ≤ 84 ∧ 3 ≤ n ∧
    CRun D126s (((3 : ℕ) : ℝ) ^ 2) (mkPt 45 0 + u • eB) eB n :=
  ⟨45, 3, by norm_num, by norm_num, le_refl 3, _, run3_126⟩

theorem L34_witness_126 : (L34Hyp D126s 3 2 (mkPt 45 0) eB 84 ∧ L34EndW D126s 3 2 (mkPt 45 0) eB ∧
      L34EndE D126s 3 2 (mkPt 45 0) eB 84) ∧
    ∃ (u : ℝ) (n : ℕ), 0 ≤ u ∧ u + (n : ℝ) * ((3 : ℕ) : ℝ) ^ 2 ≤ 84 ∧ 3 ≤ n ∧
      CRun D126s (((3 : ℕ) : ℝ) ^ 2) (mkPt 45 0 + u • eB) eB n :=
  ⟨L34_hyps_126, L34_conclusion_126⟩

theorem L34_applied_126 (H3 : L34Case3) : ∃ (u : ℝ) (n : ℕ), 0 ≤ u ∧ u + (n : ℝ) * ((3 : ℕ) : ℝ) ^ 2 ≤ 84 ∧ 3 ≤ n ∧
    CRun D126s (((3 : ℕ) : ℝ) ^ 2) (mkPt 45 0 + u • eB) eB n := by
  obtain ⟨hy, hW, hE⟩ := L34_hyps_126
  obtain ⟨hs, hirr', hng, he, hP0, hP1, hL, hn⟩ := hy
  have := printedL34_of_case3 H3 _ D126s 3 2 (mkPt 45 0) eB 84 (by norm_num) (by norm_num) (by norm_num) hs hirr' hng he hP0 hP1 hL hn hW hE
  simpa using this

/-! ### negative control: `L34EndW` fails on the base `[V0, V1]` -/

def i0 : Fin R126Tiling.tiles.length := ⟨0, by decide⟩

theorem t0_0 : (D126s.tile i0).pts 0 = mkPt 0 0 := by
  rw [tile_pt126 i0 0 0 0 0 0 (by decide)]; apply s7_ext <;> simp [mkPt]
theorem t0_1 : (D126s.tile i0).pts 1 = mkPt (0 + 9) 0 := by
  rw [tile_pt126 i0 1 729 0 0 0 (by decide)]; apply s7_ext <;> simp [mkPt] <;> (try norm_num) <;> (try ring)
theorem t0_2 : (D126s.tile i0).pts 2 = mkPt (0 + 35 / 9) (20 * s2 / 9) := by
  rw [tile_pt126 i0 2 315 0 0 180 (by decide)]; apply s7_ext <;> simp [mkPt] <;> ring

theorem no_vertex_X1 : ∀ (i : Fin R126Tiling.tiles.length) (k : Fin 3), vertexOf (R126Tiling.tiles[i.val]) k ≠ ((378 : ℤ), (0 : ℤ), (0 : ℤ), (216 : ℤ)) := by
  decide

theorem no_vertex_X2 : ∀ (i : Fin R126Tiling.tiles.length) (k : Fin 3), vertexOf (R126Tiling.tiles[i.val]) k ≠ ((567 : ℤ), (0 : ℤ), (0 : ℤ), (324 : ℤ)) := by
  decide

theorem endW_fails_base_126 : ¬ L34EndW D126s 3 2 (mkPt 0 0) eU := by
  intro h
  have hs := s2_pos
  have hV : HasV D126s i0 (mkPt 0 0) (mkPt (0 + 9) 0) (mkPt (0 + 35 / 9) (20 * s2 / 9)) := by
    rw [← t0_0, ← t0_1, ← t0_2]; exact hasV_tile rfl rfl rfl
  have hd : dist (mkPt (0 + 35 / 9) (20 * s2 / 9)) (mkPt 0 0) = ((3 : ℕ) : ℝ) ^ 2 - ((2 : ℕ) : ℝ) ^ 2 := by
    rw [dist_mk, show ((0 + 35 / 9 : ℝ) - 0) ^ 2 + (20 * s2 / 9 - 0) ^ 2 = 5 ^ 2 by have := s2_sq; nlinarith]
    rw [Real.sqrt_sq (by norm_num)]; norm_num
  have hE : mkPt (0 + 9) 0 = mkPt 0 0 + ((3 : ℕ) : ℝ) ^ 2 • eU := by
    apply s7_ext <;> simp [eU, mkPt] <;> norm_num
  have hα : (D126s.tile i0).localAngle (mkPt 0 0) = alphaT 2 3 := angle126 t0_0 t0_1 t0_2
  obtain ⟨T', hne, X, Y, t, ht, hVT, hX, hdist⟩ := h i0 (mkPt (0 + 9) 0) (mkPt (0 + 35 / 9) (20 * s2 / 9)) hV hd hE hα
  obtain ⟨k1, m1, j1, -, -, -, -, hm1, -⟩ := hVT
  have hXc : X = mkPt (35 * t / 9) (20 * s2 * t / 9) := by
    rw [hX]; apply s7_ext <;> simp [mkPt] <;> ring
  have hdX : dist X (mkPt 0 0) = 5 * t := by
    rw [hXc, dist_mk, show (35 * t / 9 - 0) ^ 2 + (20 * s2 * t / 9 - 0) ^ 2 = (5 * t) ^ 2 by have := s2_sq; nlinarith]
    exact Real.sqrt_sq (by positivity)
  rw [hdX] at hdist
  rcases hdist with h6 | h9
  · have ht' : t = 6 / 5 := by push_cast at h6; linarith
    have hXv : X = mkPt (378 / 81) (216 * s2 / 81) := by
      rw [hXc, ht']; apply s7_ext <;> simp [mkPt] <;> ring
    exact pts_ne_of_data (378 / 81) (216 * s2 / 81) 378 0 0 216 (by norm_num) (by push_cast; ring) no_vertex_X1 T' m1 (hm1.trans hXv)
  · have ht' : t = 9 / 5 := by push_cast at h9; linarith
    have hXv : X = mkPt (567 / 81) (324 * s2 / 81) := by
      rw [hXc, ht']; apply s7_ext <;> simp [mkPt] <;> ring
    exact pts_ne_of_data (567 / 81) (324 * s2 / 81) 567 0 0 324 (by norm_num) (by push_cast; ring) no_vertex_X2 T' m1 (hm1.trans hXv)

end Erdos634.Draft.BRPFW4

#print axioms Erdos634.Draft.BRPFW4.L34_witness_126
#print axioms Erdos634.Draft.BRPFW4.L34_applied_126
#print axioms Erdos634.Draft.BRPFW4.endW_fails_base_126
