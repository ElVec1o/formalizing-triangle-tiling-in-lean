import Mathlib
import Erdos634.Draft.BRPFW4L34e2

/-!
Credit: Michael Beeson and Rosu (Lemma 34), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
# BRPF W4, Lemma 34 controls e3: "P0 and P0 + L e are vertices of T" is needed  (NOTE/UNAUDITED)
On `D99s` (k = 2, m = 1; the base of the 99-tiling has tile vertices at `0, 2, 4, 7, 10, 13, 16, 19, 22, 25, 29, 33`, certified by `decide` on the vertex data):
* `P0_vertex_control_99`: `P0 = (26,0)`, `L = 7` (so `P0 + L e = (33,0)` IS a vertex): every hypothesis holds except "P0 is a vertex of T"; the end hypotheses hold vacuously (no tile has a vertex at `(26,0)`; `(33,0)` is a `beta` corner); the conclusion FAILS (`u + 8 <= 7` is impossible).
* `P1_vertex_control_99`: `P0 = (0,0)`, `L = 6` (`P0 + L e = (6,0)` is not a vertex): every hypothesis holds except "P0 + L e is a vertex of T"; the conclusion fails (`u + 8 <= 6`).
-/

open scoped Classical
open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.SideRun Erdos634.BaseBetaTargetCoord Erdos634.Draft.BRPFW4S7
  Erdos634.Draft.FluxCWitness99 Erdos634.Draft.FluxGridWitness Erdos634.Tiling99Bridge

set_option maxHeartbeats 800000
set_option maxRecDepth 8000

namespace Erdos634.Draft.BRPFW4

theorem int_sqrt15 (p q : ℤ) (h : (p : ℝ) + (q : ℝ) * s15 = 0) : p = 0 ∧ q = 0 := by
  by_cases hq : q = 0
  · subst hq; simp at h; exact ⟨by exact_mod_cast h, rfl⟩
  · exfalso
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
    have : s15 = -((p : ℝ) / q) := by field_simp; linarith
    have hir : Irrational s15 := by
      unfold s15
      exact irrational_sqrt_natCast_iff.2 (by
        rintro ⟨r, hr⟩
        have : r ≤ 4 := by nlinarith
        interval_cases r <;> norm_num at hr)
    apply hir
    exact ⟨-((p : ℚ) / q), by push_cast; rw [this]⟩

theorem pts_ne_of_data99 (x y : ℝ) (a b c d : ℤ) (hx : x = ((a : ℝ) + (b : ℝ) * s15) / 16)
    (hy : y = ((c : ℝ) + (d : ℝ) * s15) / 16)
    (hdata : ∀ (i : Fin Tiling99.tiles.length) (k : Fin 3), vertexOf (Tiling99.tiles[i.val]) k ≠ (a, b, c, d)) :
    ∀ (i : Fin Tiling99.tiles.length) (k : Fin 3), (D99s.tile i).pts k ≠ mkPt x y := by
  intro i k h
  obtain ⟨a', b', c', d', hv⟩ : ∃ a' b' c' d' : ℤ, vertexOf (Tiling99.tiles[i.val]) k = (a', b', c', d') :=
    ⟨_, _, _, _, rfl⟩
  rw [tile_pt i k a' b' c' d' hv] at h
  have h0 := congrArg (fun p : Plane => p 0) h
  have h1 := congrArg (fun p : Plane => p 1) h
  simp only [mkPt, EuclideanSpace.equiv] at h0 h1
  simp at h0 h1
  rw [hx] at h0; rw [hy] at h1
  have e1 : ((a' - a : ℤ) : ℝ) + ((b' - b : ℤ) : ℝ) * s15 = 0 := by push_cast; linarith
  have e2 : ((c' - c : ℤ) : ℝ) + ((d' - d : ℤ) : ℝ) * s15 = 0 := by push_cast; linarith
  obtain ⟨u1, u2⟩ := int_sqrt15 _ _ e1
  obtain ⟨u3, u4⟩ := int_sqrt15 _ _ e2
  apply hdata i k
  rw [hv]
  have : a' = a := by omega
  have : b' = b := by omega
  have : c' = c := by omega
  have : d' = d := by omega
  subst_vars; rfl

theorem no_vertex_26 : ∀ (i : Fin Tiling99.tiles.length) (k : Fin 3),
    vertexOf (Tiling99.tiles[i.val]) k ≠ ((416 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)) := by decide

theorem no_vertex_6 : ∀ (i : Fin Tiling99.tiles.length) (k : Fin 3),
    vertexOf (Tiling99.tiles[i.val]) k ≠ ((96 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)) := by decide

theorem P0_vertex_control_99 :
    (Erdos634.Draft.FDBBaseBetaE1.HasSides D99s.model (((1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ))
        (((2 : ℕ) : ℝ) ^ 2 - ((1 : ℕ) : ℝ) ^ 2) (((2 : ℕ) : ℝ) ^ 2) ∧
      ¬ (∃ q : ℚ, alphaT 1 2 = (q : ℝ) * Real.pi) ∧
      (∀ t (i : Fin 3), (D99s.tile t).pts i ∈ Set.range D99s.target.pts →
        (D99s.tile t).localAngle ((D99s.tile t).pts i) ≠ gammaT 1 2) ∧
      ‖eU‖ = 1 ∧ mkPt 26 0 + (7 : ℝ) • eU ∈ Set.range D99s.target.pts ∧ (0 : ℝ) < 7 ∧
      (∀ y ∈ D99s.target.carrier, 0 ≤ cross eU (y - mkPt 26 0)) ∧
      L34EndW D99s 2 1 (mkPt 26 0) eU ∧ L34EndE D99s 2 1 (mkPt 26 0) eU 7) ∧
    mkPt 26 0 ∉ Set.range D99s.target.pts ∧
    ¬ ∃ (u : ℝ) (n : ℕ), 0 ≤ u ∧ u + (n : ℝ) * ((2 : ℕ) : ℝ) ^ 2 ≤ 7 ∧ 2 ≤ n ∧
      CRun D99s (((2 : ℕ) : ℝ) ^ 2) (mkPt 26 0 + u • eU) eU n := by
  have hP1 : mkPt 26 0 + (7 : ℝ) • eU = D99s.target.pts 1 := by
    rw [D99s_target1]; apply s7_ext <;> simp [eU, mkPt] <;> norm_num
  have hs := s15_pos
  refine ⟨⟨hasSides_model, hirr, hnoG, norm_eU, ⟨1, hP1.symm⟩, by norm_num, hside 26, ?_, ?_⟩, ?_, ?_⟩
  · intro i₀ E W hV hd hE hα
    exfalso
    obtain ⟨k0, m0, j0, -, -, -, hk0, -, -⟩ := hV
    exact pts_ne_of_data99 26 0 416 0 0 0 (by norm_num) (by norm_num) no_vertex_26 i₀ k0 hk0
  · intro i₀ E W hV hd hE hα
    exfalso
    have hang : D99s.target.angleAt 1 = β44 := by rw [target_angleAt]; exact t99_angle1
    apply no_alpha_corner99 1 hang i₀
    rw [← hP1, ← alphaT_eq]; exact hα
  · rintro ⟨j, hj⟩
    rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) j with rfl | rfl | rfl
    · rw [show D99s.target.pts 0 = mkPt 0 0 from D99s_target0] at hj
      have := congrArg (fun p : Plane => p 0) hj; simp [mkPt] at this; try norm_num at this
    · rw [show D99s.target.pts 1 = mkPt 33 0 from D99s_target1] at hj
      have := congrArg (fun p : Plane => p 0) hj; simp [mkPt] at this; try norm_num at this
    · rw [show D99s.target.pts 2 = mkPt (33 / 2) (9 * s15 / 2) from D99s_target2] at hj
      have := congrArg (fun p : Plane => p 1) hj; simp [mkPt] at this; nlinarith
  · rintro ⟨u, n, hu, hun, hn, -⟩
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at hun
    nlinarith

theorem P1_vertex_control_99 :
    (Erdos634.Draft.FDBBaseBetaE1.HasSides D99s.model (((1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ))
        (((2 : ℕ) : ℝ) ^ 2 - ((1 : ℕ) : ℝ) ^ 2) (((2 : ℕ) : ℝ) ^ 2) ∧
      ¬ (∃ q : ℚ, alphaT 1 2 = (q : ℝ) * Real.pi) ∧
      (∀ t (i : Fin 3), (D99s.tile t).pts i ∈ Set.range D99s.target.pts →
        (D99s.tile t).localAngle ((D99s.tile t).pts i) ≠ gammaT 1 2) ∧
      ‖eU‖ = 1 ∧ mkPt 0 0 ∈ Set.range D99s.target.pts ∧ (0 : ℝ) < 6 ∧
      (∀ y ∈ D99s.target.carrier, 0 ≤ cross eU (y - mkPt 0 0)) ∧
      L34EndW D99s 2 1 (mkPt 0 0) eU ∧ L34EndE D99s 2 1 (mkPt 0 0) eU 6) ∧
    mkPt 0 0 + (6 : ℝ) • eU ∉ Set.range D99s.target.pts ∧
    ¬ ∃ (u : ℝ) (n : ℕ), 0 ≤ u ∧ u + (n : ℝ) * ((2 : ℕ) : ℝ) ^ 2 ≤ 6 ∧ 2 ≤ n ∧
      CRun D99s (((2 : ℕ) : ℝ) ^ 2) (mkPt 0 0 + u • eU) eU n := by
  have hP1 : mkPt 0 0 + (6 : ℝ) • eU = mkPt 6 0 := by apply s7_ext <;> simp [eU, mkPt]
  have hs := s15_pos
  refine ⟨⟨hasSides_model, hirr, hnoG, norm_eU, ⟨0, D99s_target0⟩, by norm_num, hside 0, ?_, ?_⟩, ?_, ?_⟩
  · intro i₀ E W hV hd hE hα
    exfalso
    have hang : D99s.target.angleAt 0 = β44 := by rw [target_angleAt]; exact t99_angle0
    apply no_alpha_corner99 0 hang i₀
    rw [D99s_target0, ← alphaT_eq]; exact hα
  · intro i₀ E W hV hd hE hα
    exfalso
    obtain ⟨k0, m0, j0, -, -, -, hk0, -, -⟩ := hV
    rw [hP1] at hk0
    exact pts_ne_of_data99 6 0 96 0 0 0 (by norm_num) (by norm_num) no_vertex_6 i₀ k0 hk0
  · rintro ⟨j, hj⟩
    rw [hP1] at hj
    rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) j with rfl | rfl | rfl
    · rw [show D99s.target.pts 0 = mkPt 0 0 from D99s_target0] at hj
      have := congrArg (fun p : Plane => p 0) hj; simp [mkPt] at this; try norm_num at this
    · rw [show D99s.target.pts 1 = mkPt 33 0 from D99s_target1] at hj
      have := congrArg (fun p : Plane => p 0) hj; simp [mkPt] at this; try norm_num at this
    · rw [show D99s.target.pts 2 = mkPt (33 / 2) (9 * s15 / 2) from D99s_target2] at hj
      have := congrArg (fun p : Plane => p 1) hj; simp [mkPt] at this; nlinarith
  · rintro ⟨u, n, hu, hun, hn, -⟩
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at hun
    nlinarith

end Erdos634.Draft.BRPFW4

#print axioms Erdos634.Draft.BRPFW4.P0_vertex_control_99
#print axioms Erdos634.Draft.BRPFW4.P1_vertex_control_99
