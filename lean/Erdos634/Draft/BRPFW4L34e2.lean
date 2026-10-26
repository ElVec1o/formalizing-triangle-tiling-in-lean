import Mathlib
import Erdos634.Draft.BRPFW4L34e1
import Erdos634.Draft.BRPFW4Wit2

/-!
Credit: Michael Beeson and Rosu (Lemma 34), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
# BRPF W4, Lemma 34 controls e2: the no-gamma hypothesis in isolation, and `||e|| = 1` is needed  (NOTE/UNAUDITED)
* `nogamma_control_twD`: on the one-tile dissection `twD` (tile `(2,3,4)`, `k = 2`, `m = 1`) with the side `S = [V1, V2]` (the `a` edge, length 2, `V1 = (4,0)`, `V2 = (21/8, sqrt 135 / 8)`) EVERY hypothesis of `PrintedL34` holds
  except "no tile has its gamma angle at a vertex of `T`" (the tile has `gamma` at `V2`); both end hypotheses hold vacuously (the only tile has `beta` at `V1` and `gamma` at `V2`, never `alpha`); the conclusion FAILS (no work item for two `c` edges of length 4 on a side of length 2).
* `unit_control_99`: the hypothesis `||e|| = 1` is NEEDED: on `D99s` with `e = 2 eU` (P0 = (0,0), L = 33/2) every other hypothesis holds (both end hypotheses vacuously, since no tile has two vertices 8 apart) and the conclusion fails.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.SideRun Erdos634.BaseBetaTargetCoord Erdos634.Draft.BRPFW4S7
  Erdos634.Draft.FluxCWitness99 Erdos634.Draft.FluxGridWitness

namespace Erdos634.Draft.BRPFW4

/-! ### the no-gamma control on the one-tile dissection -/

noncomputable def eT : Plane := mkPt (-11 / 16) (s135 / 16)

theorem norm_eT : ‖eT‖ = 1 := by
  unfold eT; rw [norm_mk, show (-11 / 16 : ℝ) ^ 2 + (s135 / 16) ^ 2 = 1 by have := s135_sq; nlinarith]; simp

theorem tw_loc1 : (twD.tile 0).localAngle (tw.pts 1) = betaT 1 2 := by
  show tw.localAngle (tw.pts 1) = _
  rw [Tri.localAngle_vertex]
  have h1 : (1 + 1 : Fin 3) = 2 := by decide
  have h2 : (1 + 2 : Fin 3) = 0 := by decide
  rw [h1, h2]; exact beta_tw

theorem tw_loc2 : (twD.tile 0).localAngle (tw.pts 2) = 2 * alphaT 1 2 + betaT 1 2 := by
  show tw.localAngle (tw.pts 2) = _
  rw [Tri.localAngle_vertex]
  have h1 : (2 + 1 : Fin 3) = 0 := by decide
  have h2 : (2 + 2 : Fin 3) = 1 := by decide
  rw [h1, h2]; exact gamma_tw

theorem alphaT12_pos : 0 < alphaT 1 2 := by
  have hm : (0 : ℝ) ≤ alphaT 1 2 := by
    rw [← alpha_tw]; exact EuclideanGeometry.angle_nonneg _ _ _
  rcases hm.lt_or_eq with h | h
  · exact h
  · exfalso
    have := cos_alpha_tw
    rw [alpha_tw, ← h] at this; simp at this; norm_num at this

theorem betaT12_pos : 0 < betaT 1 2 := by
  have hm : (0 : ℝ) ≤ betaT 1 2 := by
    rw [← beta_tw]; exact EuclideanGeometry.angle_nonneg _ _ _
  rcases hm.lt_or_eq with h | h
  · exact h
  · exfalso
    have := cos_beta_tw
    rw [beta_tw, ← h] at this; simp at this; norm_num at this

theorem alpha_ne_beta12 : alphaT 1 2 ≠ betaT 1 2 := by
  intro h
  have h1 := cos_alpha_tw
  have h2 := cos_beta_tw
  rw [alpha_tw] at h1; rw [beta_tw, ← h] at h2
  rw [h1] at h2; norm_num at h2

theorem hside_tw : ∀ y ∈ twD.target.carrier, 0 ≤ cross eT (y - tw.pts 1) := by
  apply side_halfplane
  intro i
  have := s135_pos
  fin_cases i
  · show 0 ≤ cross eT (tw.pts 0 - tw.pts 1)
    rw [tw_pts0, tw_pts1]; unfold cross eT; simp [mkPt]; positivity
  · show 0 ≤ cross eT (tw.pts 1 - tw.pts 1)
    simp [cross]
  · show 0 ≤ cross eT (tw.pts 2 - tw.pts 1)
    rw [tw_pts2, tw_pts1]; unfold cross eT; simp [mkPt]; nlinarith

theorem P1_tw : tw.pts 1 + (2 : ℝ) • eT = tw.pts 2 := by
  rw [tw_pts1, tw_pts2]; apply s7_ext <;> simp [eT, mkPt] <;> (try norm_num) <;> (try ring)

theorem hasSides_twD : Erdos634.Draft.FDBBaseBetaE1.HasSides twD.model (((1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ))
    (((2 : ℕ) : ℝ) ^ 2 - ((1 : ℕ) : ℝ) ^ 2) (((2 : ℕ) : ℝ) ^ 2) := by
  refine ⟨1, ?_, ?_, ?_⟩
  · show dist (tw.pts 1) (tw.pts 2) = _
    rw [tw_d12]; norm_num
  · show dist (tw.pts 2) (tw.pts 0) = _
    rw [tw_d20]; norm_num
  · show dist (tw.pts 0) (tw.pts 1) = _
    rw [tw_d01]; norm_num

theorem nogamma_control_twD :
    (Erdos634.Draft.FDBBaseBetaE1.HasSides twD.model (((1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ))
        (((2 : ℕ) : ℝ) ^ 2 - ((1 : ℕ) : ℝ) ^ 2) (((2 : ℕ) : ℝ) ^ 2) ∧
      ¬ (∃ q : ℚ, alphaT 1 2 = (q : ℝ) * Real.pi) ∧ ‖eT‖ = 1 ∧ tw.pts 1 ∈ Set.range twD.target.pts ∧
      tw.pts 1 + (2 : ℝ) • eT ∈ Set.range twD.target.pts ∧ (0 : ℝ) < 2 ∧
      (∀ y ∈ twD.target.carrier, 0 ≤ cross eT (y - tw.pts 1)) ∧
      L34EndW twD 2 1 (tw.pts 1) eT ∧ L34EndE twD 2 1 (tw.pts 1) eT 2) ∧
    ¬ (∀ t (i : Fin 3), (twD.tile t).pts i ∈ Set.range twD.target.pts →
        (twD.tile t).localAngle ((twD.tile t).pts i) ≠ gammaT 1 2) ∧
    ¬ ∃ (u : ℝ) (n : ℕ), 0 ≤ u ∧ u + (n : ℝ) * ((2 : ℕ) : ℝ) ^ 2 ≤ 2 ∧ 2 ≤ n ∧
      CRun twD (((2 : ℕ) : ℝ) ^ 2) (tw.pts 1 + u • eT) eT n := by
  refine ⟨⟨hasSides_twD, alphaT_irr 1 2 (by norm_num) (by norm_num), norm_eT, ⟨1, rfl⟩, ⟨2, P1_tw.symm⟩,
    by norm_num, hside_tw, ?_, ?_⟩, twD_gamma_obstruction, ?_⟩
  · intro i₀ E W hV hd hE hα
    exfalso
    have : i₀ = 0 := Subsingleton.elim _ _
    subst this
    rw [tw_loc1] at hα
    exact alpha_ne_beta12 hα.symm
  · intro i₀ E W hV hd hE hα
    exfalso
    have : i₀ = 0 := Subsingleton.elim _ _
    subst this
    rw [P1_tw, tw_loc2] at hα
    have := alphaT12_pos; have := betaT12_pos
    linarith
  · rintro ⟨u, n, hu, hun, hn, -⟩
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at hun
    nlinarith

/-! ### `||e|| = 1` is needed -/

theorem tile99_dist_le (i : Fin Tiling99.tiles.length) (j k : Fin 3) :
    dist ((D99s.tile i).pts j) ((D99s.tile i).pts k) ≤ 4 := by
  obtain ⟨f, σ, hf⟩ := D99s.tiles_congruent i
  have h1 := hf j
  have h2 := hf k
  have : dist ((D99s.tile i).pts j) ((D99s.tile i).pts k) = dist (D99s.model.pts (σ j)) (D99s.model.pts (σ k)) := by
    rw [← h1, ← h2]; exact (f.dist_eq _ _).symm
  rw [this, model_dist]
  have hb : ∀ a b : Fin 3, dist (M99.pts a) (M99.pts b) ≤ 64 := by
    intro a b
    have d01 := m99_d01; have d12 := m99_d12; have d20 := m99_d20
    fin_cases a <;> fin_cases b <;> simp [dist_self, dist_comm] <;> first | linarith | (rw [dist_comm]; linarith)
  have := hb (σ j) (σ k)
  linarith

theorem hasV_dist_le {t : Fin Tiling99.tiles.length} {A B W : Plane} (h : HasV D99s t A B W) : dist A B ≤ 4 := by
  obtain ⟨k, m, j, -, -, -, hk, hm, -⟩ := h
  rw [← hk, ← hm]; exact tile99_dist_le t k m

noncomputable def e2U : Plane := (2 : ℝ) • eU

theorem norm_e2U : ‖e2U‖ = 2 := by
  unfold e2U; rw [norm_smul, norm_eU]; norm_num

theorem cross_e2U (v : Plane) : cross e2U v = 2 * cross eU v := by
  unfold e2U cross; simp; ring

theorem unit_control_99 :
    (Erdos634.Draft.FDBBaseBetaE1.HasSides D99s.model (((1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ))
        (((2 : ℕ) : ℝ) ^ 2 - ((1 : ℕ) : ℝ) ^ 2) (((2 : ℕ) : ℝ) ^ 2) ∧
      ¬ (∃ q : ℚ, alphaT 1 2 = (q : ℝ) * Real.pi) ∧
      (∀ t (i : Fin 3), (D99s.tile t).pts i ∈ Set.range D99s.target.pts →
        (D99s.tile t).localAngle ((D99s.tile t).pts i) ≠ gammaT 1 2) ∧
      mkPt 0 0 ∈ Set.range D99s.target.pts ∧ mkPt 0 0 + (33 / 2 : ℝ) • e2U ∈ Set.range D99s.target.pts ∧
      (0 : ℝ) < 33 / 2 ∧ (∀ y ∈ D99s.target.carrier, 0 ≤ cross e2U (y - mkPt 0 0)) ∧
      L34EndW D99s 2 1 (mkPt 0 0) e2U ∧ L34EndE D99s 2 1 (mkPt 0 0) e2U (33 / 2)) ∧
    ‖e2U‖ ≠ 1 ∧
    ¬ ∃ (u : ℝ) (n : ℕ), 0 ≤ u ∧ u + (n : ℝ) * ((2 : ℕ) : ℝ) ^ 2 ≤ 33 / 2 ∧ 2 ≤ n ∧
      CRun D99s (((2 : ℕ) : ℝ) ^ 2) (mkPt 0 0 + u • e2U) e2U n := by
  have hnc : ‖(((2 : ℕ) : ℝ) ^ 2) • e2U‖ = 8 := by
    rw [norm_smul, norm_e2U]; norm_num
  have hP1 : mkPt 0 0 + (33 / 2 : ℝ) • e2U = D99s.target.pts 1 := by
    rw [D99s_target1]; apply s7_ext <;> simp [e2U, eU, mkPt] <;> norm_num
  refine ⟨⟨hasSides_model, hirr, hnoG, ⟨0, D99s_target0⟩, ⟨1, hP1.symm⟩, by norm_num, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro y hy
    rw [cross_e2U]
    have := hside 0 y hy
    linarith
  · intro i₀ E W hV hd hE hα
    exfalso
    have h4 := hasV_dist_le hV
    rw [hE, dist_self_add_right, hnc] at h4
    norm_num at h4
  · intro i₀ E W hV hd hE hα
    exfalso
    have h4 := hasV_dist_le hV
    rw [hE, dist_self_sub_right, hnc] at h4
    norm_num at h4
  · rw [norm_e2U]; norm_num
  · rintro ⟨u, n, hu, hun, hn, t, ht⟩
    obtain ⟨W, hV, -⟩ := ht 0 (by omega)
    have h4 := hasV_dist_le hV
    have e1 : mkPt 0 0 + u • e2U + (((0 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) ^ 2)) • e2U = mkPt 0 0 + u • e2U := by simp
    have e2 : mkPt 0 0 + u • e2U + ((((0 : ℕ) : ℝ) + 1) * (((2 : ℕ) : ℝ) ^ 2)) • e2U
        = (mkPt 0 0 + u • e2U) + (((2 : ℕ) : ℝ) ^ 2) • e2U := by simp
    rw [e1, e2, dist_self_add_right, hnc] at h4
    norm_num at h4

end Erdos634.Draft.BRPFW4

#print axioms Erdos634.Draft.BRPFW4.nogamma_control_twD
#print axioms Erdos634.Draft.BRPFW4.unit_control_99
