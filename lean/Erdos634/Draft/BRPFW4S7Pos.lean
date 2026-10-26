import Mathlib
import Erdos634.Draft.BRPFW4S7D44
import Erdos634.Draft.BRPFW4S7O
import Erdos634.Draft.BRPFW4L34Final
import Erdos634.Draft.BRPFW4L34d1
import Erdos634.Draft.B633NC
import Erdos634.Draft.BRPFW4S7N

/-!
# BRPF W4, S7 (module Pos): a positive instance of printed Lemma 34 whose end hypothesis fires non-vacuously

NOTE, UNAUDITED.  Credit: Beeson-Rosu (arXiv 2607.23453 v3, Section 11, Lemma 34), Beeson, Laczkovich, Bonfioli, Zhang, Paliy, Herdt.  Formalization debt, not progress on the /goal outcomes.
`endW44`: on `D44s` (the 44-tiling scaled by `1/8`, tile `(2,3,4)`), at the apex `U` of the target, the west end hypothesis of `PrintedL34` for the side from `U` to `(0,0)` holds and is NOT vacuous: tile 42 has `alpha` at `U`
with its `c` edge on the side (two distinct tiles with `c` edges on the same side from `U` would overlap: `two_north_tiles`), and tile 41 lies on the ray along its `b` edge with a `c` edge.  `endE44`: the east end `(0,0)` is a `beta`
corner, so no tile has `alpha` there (vacuous).  `L34_positive_44`: `printedL34` applied: a run of at least `k = 2` `c` edges on the side.
-/

open scoped Classical
namespace Erdos634.Draft.BRPFW4S7P
open Erdos634.Geometry Erdos634.CertCoord Erdos634.Tiling44Bridge Erdos634.Z15Real Erdos634.Realizable
  Erdos634.Draft.FluxGridWitness Erdos634.Draft.BRPFW4 Erdos634.Draft.SideRun Erdos634.Draft.BRPFW4S7
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

theorem beta44_pos' : 0 < β44 := by
  rcases β44_mem.1.lt_or_eq with h | h
  · exact h
  · exfalso
    have : Real.cos β44 = 1 := by rw [← h]; simp
    rw [cos_β44] at this; norm_num at this

theorem model44_angle (j : Fin 3) : D44s.model.angleAt j = M44.angleAt j := by
  show cornerAngle (D44s.model.pts (j + 1)) (D44s.model.pts j) (D44s.model.pts (j + 2)) = _
  rw [model_pts8, model_pts8, model_pts8]
  exact Erdos634.Draft.ThmDRun.angle_homothety _ _ _ (by norm_num) _ _ _

theorem hmodel44 : ∀ (i : Fin Tiling44.tiles.length) (j : Fin 3),
    cornerAngle ((D44s.tile i).pts (j + 1)) ((D44s.tile i).pts j) ((D44s.tile i).pts (j + 2))
      ∈ ({α44, β44, 2 * α44 + β44} : Finset ℝ) := by
  intro i j
  have hp := Erdos634.Draft.B633NC.congr_angle_perm (D44s.tiles_congruent i)
  have hmem : (D44s.tile i).angleAt j ∈ [D44s.model.angleAt 0, D44s.model.angleAt 1, D44s.model.angleAt 2] := by
    rw [← hp.mem_iff]
    fin_cases j <;> simp
  rw [model44_angle, model44_angle, model44_angle] at hmem
  have e0 : M44.angleAt 0 = β44 := rfl
  have e1 : M44.angleAt 1 = 2 * α44 + β44 := Erdos634.Draft.FluxRow11Witness.γ44_eq'
  have e2 : M44.angleAt 2 = α44 := rfl
  rw [e0, e1, e2] at hmem
  have : (D44s.tile i).angleAt j = cornerAngle ((D44s.tile i).pts (j + 1)) ((D44s.tile i).pts j) ((D44s.tile i).pts (j + 2)) := rfl
  rw [← this]
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem no_alpha_corner44 (k : Fin 3) (hk : D44s.target.angleAt k = β44) (i : Fin Tiling44.tiles.length) :
    (D44s.tile i).localAngle (D44s.target.pts k) ≠ α44 :=
  no_alpha_at_beta_corner D44s rfl three_α_two_β α44_irr alpha_pos beta44_pos' hmodel44 k hk i

theorem cross_ne_zero_of_hasV {N : ℕ} (D : CongruentDissection N) {t : Fin N} {A B C : Plane} (h : HasV D t A B C) :
    cross (B - A) (C - A) ≠ 0 := by
  obtain ⟨k, m, j, hkm, hkj, hmj, hk, hm, hj⟩ := h
  have hd := (D.tile t).det_ne_zero
  rw [← hk, ← hm, ← hj]
  have hp := Erdos634.Draft.BRPFW4S7N.perm3 k m j hkm hkj hmj
  unfold Tri.det at hd
  rcases hp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    (intro hc; apply hd; unfold cross at hc; simp only [PiLp.sub_apply] at hc ⊢; linarith)

/-- the end hypothesis at the east end `(0,0)` (a `beta` corner) holds vacuously -/
theorem endE44 : L34EndE D44s 2 1 UB eB 16 := by
  intro i₀ E W hV hd hE hα
  exfalso
  have hP : UB + (16 : ℝ) • eB = D44s.target.pts 0 := by
    rw [D44s_target0]; apply s7_ext <;> simp [UB, eB, mkPt] <;> norm_num <;> ring
  have hang : D44s.target.angleAt 0 = β44 := by rw [target_angleAt8]; exact t_angle0
  apply no_alpha_corner44 0 hang i₀
  rw [← hP, ← alphaT_eq]
  exact hα

theorem l34Hyp44 : L34Hyp D44s 2 1 UB eB 16 := by
  refine ⟨hasSides_model8, hirr, hnoG8, norm_eB, ⟨2, D44s_target2⟩, ⟨0, ?_⟩, by norm_num, hsideB⟩
  rw [D44s_target0]; apply s7_ext <;> simp [UB, eB, mkPt] <;> norm_num <;> ring

theorem hasV_j42 : HasV D44s j42 UB (UB + (((2 : ℕ) : ℝ) ^ 2) • eB) (UB + ((((2 : ℕ) : ℝ) ^ 2 - ((1 : ℕ) : ℝ) ^ 2)) • jB) := by
  have hc : UB + (((2 : ℕ) : ℝ) ^ 2) • eB = mkPt (33 / 4) (9 * s15 / 4) := by
    apply s7_ext <;> simp [UB, eB, mkPt] <;> norm_num <;> ring
  have hb : UB + ((((2 : ℕ) : ℝ) ^ 2 - ((1 : ℕ) : ℝ) ^ 2)) • jB = mkPt (41 / 4) (9 * s15 / 4) := by
    apply s7_ext <;> simp [UB, jB, mkPt] <;> norm_num <;> ring
  rw [hc, hb]
  exact ⟨2, 0, 1, by decide, by decide, by decide, u42_2, u42_0, u42_1⟩

theorem cross_smul_left' (r : ℝ) (u v : Plane) : cross (r • u) v = r * cross u v := by
  unfold cross; simp; ring

theorem cross_eB_jB : 0 < cross eB jB := tile1B.1

/-- the end hypothesis at the west end (the apex `U`) is NON-VACUOUS: tile 42 has `alpha` at `U` with its `c` edge on the side, and tile 41 supplies the tile on the ray along the `b` edge -/
theorem endW44 : L34EndW D44s 2 1 UB eB := by
  intro i₀ E W hV hd hE hα
  obtain ⟨k, m, j, hkm, hkj, hmj, hk, hm, hj⟩ := hV
  have hWc : W ∈ D44s.target.carrier := tile_subset_target D44s.toDissection i₀ (subset_convexHull ℝ _ ⟨j, hj⟩)
  have hn := hsideB W hWc
  have hEU : E - UB = (((2 : ℕ) : ℝ) ^ 2) • eB := by rw [hE]; abel
  have hne : cross eB (W - UB) ≠ 0 := by
    have h := cross_ne_zero_of_hasV D44s ⟨k, m, j, hkm, hkj, hmj, hk, hm, hj⟩
    rw [hEU, cross_smul_left'] at h
    intro h0; apply h; rw [h0]; ring
  have hWn : 0 < cross eB (W - UB) := lt_of_le_of_ne hn (Ne.symm hne)
  have hjn : 0 < cross eB ((UB + ((((2 : ℕ) : ℝ) ^ 2 - ((1 : ℕ) : ℝ) ^ 2)) • jB) - UB) := by
    have : (UB + ((((2 : ℕ) : ℝ) ^ 2 - ((1 : ℕ) : ℝ) ^ 2)) • jB) - UB = ((((2 : ℕ) : ℝ) ^ 2 - ((1 : ℕ) : ℝ) ^ 2)) • jB := by abel
    rw [this]
    have hc := cross_eB_jB
    unfold cross at hc ⊢; simp at hc ⊢; nlinarith
  have hi : i₀ = j42 := by
    by_contra hne'
    exact Erdos634.Draft.BRPFW4S7O.two_north_tiles D44s hne' (l1 := ((2 : ℕ) : ℝ) ^ 2) (l2 := ((2 : ℕ) : ℝ) ^ 2) (by norm_num) (by norm_num)
      ⟨k, m, j, hkm, hkj, hmj, hk, hm, hj⟩ hasV_j42 hEU (by abel) hWn hjn
  subst hi
  have hk2 : k = 2 := Erdos634.Draft.BRPFW4S7O.tile_pts_inj D44s _ (hk.trans u42_2.symm)
  subst hk2
  have hEeq : E = mkPt (33 / 4) (9 * s15 / 4) := by
    rw [hE]; apply s7_ext <;> simp [UB, eB, mkPt] <;> norm_num <;> ring
  have hm0 : m = 0 := Erdos634.Draft.BRPFW4S7O.tile_pts_inj D44s _ (hm.trans (hEeq.trans u42_0.symm))
  subst hm0
  have hj1 : j = 1 := by fin_cases j <;> simp_all
  subst hj1
  have hWeq : W = mkPt (41 / 4) (9 * s15 / 4) := hj.symm.trans u42_1
  have := s15_pos
  refine ⟨j41, by decide, mkPt 10 (2 * s15), mkPt (47 / 4) (9 * s15 / 4), 4 / 3, by norm_num,
    ⟨2, 0, 1, by decide, by decide, by decide, u41_2, u41_0, u41_1⟩, ?_, Or.inr ?_⟩
  · rw [hWeq]; apply s7_ext <;> simp [UB, mkPt] <;> ring
  · unfold UB; rw [dist_mk, show ((10 : ℝ) - 11) ^ 2 + (2 * s15 - 3 * s15) ^ 2 = 4 ^ 2 by have := s15_sq; nlinarith]
    rw [Real.sqrt_sq (by norm_num)]; norm_num

/-- **A positive instance of printed Lemma 34 in which the end hypothesis FIRES**: on the real dissection `D44s` (the 44-tiling scaled by `1/8`), the side from the apex `U` to the vertex `(0,0)` (`L = 16`): all standing hypotheses
hold, the west end hypothesis holds NON-VACUOUSLY (`endW44`: `U` carries tile 42 with `alpha`, and tile 41 lies on the ray along its `b` edge), the east end hypothesis holds vacuously (`beta` corner), and the conclusion holds: a run of at
least `k = 2` `c` edges. -/
theorem L34_positive_44 : ∃ (u : ℝ) (n : ℕ), 0 ≤ u ∧ u + (n : ℝ) * ((2 : ℕ) : ℝ) ^ 2 ≤ 16 ∧ 2 ≤ n ∧
    CRun D44s (((2 : ℕ) : ℝ) ^ 2) (UB + u • eB) eB n := by
  have := Erdos634.Draft.BRPFW4.printedL34 _ D44s 2 1 UB eB 16 (by norm_num) (by norm_num) (by norm_num)
    hasSides_model8 hirr hnoG8 norm_eB ⟨2, D44s_target2⟩ ⟨0, by rw [D44s_target0]; apply s7_ext <;> simp [UB, eB, mkPt] <;> norm_num <;> ring⟩
    (by norm_num) hsideB endW44 endE44
  simpa using this

end Erdos634.Draft.BRPFW4S7P

#print axioms Erdos634.Draft.BRPFW4S7P.endW44
#print axioms Erdos634.Draft.BRPFW4S7P.L34_positive_44
