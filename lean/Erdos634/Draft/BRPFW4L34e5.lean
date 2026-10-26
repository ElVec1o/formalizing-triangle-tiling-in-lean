import Mathlib
import Erdos634.Draft.BRPFW4L34e4

/-!
Credit: Michael Beeson and Rosu (Lemma 34), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
# BRPF W4, Lemma 34 controls e5: `L34EndE` fails alone (the control itself)  (NOTE/UNAUDITED)
See `BRPFW4L34e4` for the setting.  `endE_control_126`: on `D126s`, side `[V2, V0]`, all hypotheses of `PrintedL34` except `L34EndE` hold, and `L34EndE` fails.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.CertCoord Erdos634.R126TilingBridge Erdos634.Z2Real Erdos634.Realizable
  Erdos634.Draft.SideRun Erdos634.Draft.BRPFW4S7 Erdos634.Draft.BRPFW4S7K3

set_option maxHeartbeats 800000
set_option maxRecDepth 8000

namespace Erdos634.Draft.BRPFW4

noncomputable def ec : Plane := mkPt (-17 / 81) (-56 * s2 / 81)

theorem norm_ec : ‖ec‖ = 1 := by
  unfold ec; rw [norm_mk, show (-17 / 81 : ℝ) ^ 2 + (-56 * s2 / 81) ^ 2 = 1 by have := s2_sq; nlinarith]; simp

theorem cross_ec (v : Plane) : cross ec v = (-17 / 81) * v 1 - (-56 * s2 / 81) * v 0 := by
  unfold cross ec; simp [mkPt]

theorem hP1ec : mkPt 17 (56 * s2) + (81 : ℝ) • ec = mkPt 0 0 := by
  apply s7_ext <;> simp [ec, mkPt] <;> ring

theorem hside126C : ∀ y ∈ D126s.target.carrier, 0 ≤ cross ec (y - mkPt 17 (56 * s2)) := by
  apply side_halfplane
  intro i
  rw [cross_ec]
  have := s2_pos
  fin_cases i
  · show 0 ≤ (-17 / 81) * (D126s.target.pts 0 - mkPt 17 (56 * s2)) 1 - (-56 * s2 / 81) * (D126s.target.pts 0 - mkPt 17 (56 * s2)) 0
    rw [D126s_target0]; simp [mkPt]; nlinarith
  · show 0 ≤ (-17 / 81) * (D126s.target.pts 1 - mkPt 17 (56 * s2)) 1 - (-56 * s2 / 81) * (D126s.target.pts 1 - mkPt 17 (56 * s2)) 0
    rw [D126s_target1]; simp [mkPt]; nlinarith
  · show 0 ≤ (-17 / 81) * (D126s.target.pts 2 - mkPt 17 (56 * s2)) 1 - (-56 * s2 / 81) * (D126s.target.pts 2 - mkPt 17 (56 * s2)) 0
    rw [D126s_target2]; simp [mkPt]

def i1 : Fin R126Tiling.tiles.length := ⟨1, by decide⟩

theorem t1_0 : (D126s.tile i1).pts 0 = mkPt 0 0 := by
  rw [tile_pt126 i1 0 0 0 0 0 (by decide)]; apply s7_ext <;> simp [mkPt]
theorem t1_1 : (D126s.tile i1).pts 1 = mkPt (35 / 9) (20 * s2 / 9) := by
  rw [tile_pt126 i1 1 315 0 0 180 (by decide)]; apply s7_ext <;> simp [mkPt] <;> (try norm_num) <;> (try ring)
theorem t1_2 : (D126s.tile i1).pts 2 = mkPt (17 / 9) (56 * s2 / 9) := by
  rw [tile_pt126 i1 2 153 0 0 504 (by decide)]; apply s7_ext <;> simp [mkPt] <;> (try norm_num) <;> (try ring)

theorem endE_control_126 :
    (Erdos634.Draft.FDBBaseBetaE1.HasSides D126s.model (((2 : ℕ) : ℝ) * ((3 : ℕ) : ℝ))
        (((3 : ℕ) : ℝ) ^ 2 - ((2 : ℕ) : ℝ) ^ 2) (((3 : ℕ) : ℝ) ^ 2) ∧
      ¬ (∃ q : ℚ, alphaT 2 3 = (q : ℝ) * Real.pi) ∧
      (∀ t (i : Fin 3), (D126s.tile t).pts i ∈ Set.range D126s.target.pts →
        (D126s.tile t).localAngle ((D126s.tile t).pts i) ≠ gammaT 2 3) ∧
      ‖ec‖ = 1 ∧ mkPt 17 (56 * s2) ∈ Set.range D126s.target.pts ∧
      mkPt 17 (56 * s2) + (81 : ℝ) • ec ∈ Set.range D126s.target.pts ∧ (0 : ℝ) < 81 ∧
      (∀ y ∈ D126s.target.carrier, 0 ≤ cross ec (y - mkPt 17 (56 * s2))) ∧
      L34EndW D126s 3 2 (mkPt 17 (56 * s2)) ec) ∧
    ¬ L34EndE D126s 3 2 (mkPt 17 (56 * s2)) ec 81 := by
  have hs := s2_pos
  refine ⟨⟨hasSides_model126, hirr23, hnoG126, norm_ec, ⟨2, D126s_target2.trans rfl ▸ rfl⟩, ⟨0, ?_⟩, by norm_num,
    hside126C, ?_⟩, ?_⟩
  · rw [hP1ec]; exact D126s_target0
  · intro i₀ E W hV hd hE hα
    exfalso
    apply no_alpha_corner126 2 target126_angle2 i₀
    rw [D126s_target2]; exact hα
  · intro h
    have hV : HasV D126s i1 (mkPt 17 (56 * s2) + (81 : ℝ) • ec) (mkPt (17 / 9) (56 * s2 / 9)) (mkPt (35 / 9) (20 * s2 / 9)) := by
      rw [hP1ec, ← t1_0, ← t1_1, ← t1_2]
      exact ⟨0, 2, 1, by decide, by decide, by decide, rfl, rfl, rfl⟩
    have hd : dist (mkPt (35 / 9) (20 * s2 / 9)) (mkPt 17 (56 * s2) + (81 : ℝ) • ec) = ((3 : ℕ) : ℝ) ^ 2 - ((2 : ℕ) : ℝ) ^ 2 := by
      rw [hP1ec, dist_mk, show ((35 / 9 : ℝ) - 0) ^ 2 + (20 * s2 / 9 - 0) ^ 2 = 5 ^ 2 by have := s2_sq; nlinarith]
      rw [Real.sqrt_sq (by norm_num)]; norm_num
    have hE : mkPt (17 / 9) (56 * s2 / 9) = (mkPt 17 (56 * s2) + (81 : ℝ) • ec) - (((3 : ℕ) : ℝ) ^ 2) • ec := by
      rw [hP1ec]; apply s7_ext <;> simp [ec, mkPt] <;> ring
    have hα : (D126s.tile i1).localAngle (mkPt 17 (56 * s2) + (81 : ℝ) • ec) = alphaT 2 3 := by
      rw [hP1ec, ← t1_0, Tri.localAngle_vertex]
      have e1 : (0 : Fin 3) + 1 = 1 := rfl
      have e2 : (0 : Fin 3) + 2 = 2 := rfl
      rw [e1, e2, t1_0, t1_1, t1_2]
      have hc := cosAng_eq (mkPt (35 / 9) (20 * s2 / 9)) (mkPt 0 0) (mkPt (17 / 9) (56 * s2 / 9)) 5 9 6 (7 / 9)
        (by rw [dist_mk, show ((35 / 9 : ℝ) - 0) ^ 2 + (20 * s2 / 9 - 0) ^ 2 = 5 ^ 2 by have := s2_sq; nlinarith]
            exact Real.sqrt_sq (by norm_num))
        (by rw [dist_mk, show ((17 / 9 : ℝ) - 0) ^ 2 + (56 * s2 / 9 - 0) ^ 2 = 9 ^ 2 by have := s2_sq; nlinarith]
            exact Real.sqrt_sq (by norm_num))
        (by rw [dist_mk, show ((35 / 9 : ℝ) - 17 / 9) ^ 2 + (20 * s2 / 9 - 56 * s2 / 9) ^ 2 = 6 ^ 2 by have := s2_sq; nlinarith]
            exact Real.sqrt_sq (by norm_num))
        (by norm_num) (by norm_num) (by norm_num)
      exact Real.injOn_cos (cornerAngle_mem _ _ _) alphaT23_mem (hc.trans cos_alphaT23.symm)
    obtain ⟨T', hne, X, Y, t, ht, hVT, hX, hdist⟩ := h i1 _ _ hV hd hE hα
    obtain ⟨k1, m1, j1, -, -, -, -, hm1, -⟩ := hVT
    rw [hP1ec] at hX hdist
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

#print axioms Erdos634.Draft.BRPFW4.endE_control_126
