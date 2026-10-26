import Mathlib
import Erdos634.Draft.BRPFW4L34d1
import Erdos634.Draft.BRPFW4S7Ctl
import Erdos634.Draft.B633NC

/-!
Credit: Michael Beeson and Rosu (Lemma 34), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
# BRPF W4, Lemma 34 witnesses d2: ALL hypotheses of `PrintedL34` on a real dissection, and its conclusion  (NOTE/UNAUDITED)
Dissection `D99s` (the 99-tiling scaled by `1/16`, tile `(2,3,4)`, `k = 2`, `m = 1`), side `S = [(0,0), (33,0)]` (the base; both corners have the target angle `beta`).
* `endW_D99s`, `endE_D99s`: the printed end hypotheses hold (VACUOUSLY: a corner of angle `beta` is covered by one `beta` tile, `no_alpha_at_beta_corner`, so no tile has its alpha angle there).
* `L34_hyps_D99s`: `L34Hyp`, `L34EndW`, `L34EndE` together hold on `D99s` (every hypothesis of `PrintedL34` is satisfied by a real dissection).
* `run2_D99s`, `L34_conclusion_D99s`: the conclusion of `PrintedL34` is TRUE there: tiles 17 and 19 are two consecutive `c` edges `[25,29]`, `[29,33]` (`n = 2 >= k = 2`, `u = 25`).
* `L34_applied_D99s`: `printedL34_of_case3 H3` applied to this instance.
Honest scope: `k = 2` forces runs of length `>= 2`; the end hypotheses are vacuous at the corners; the hypotheses are jointly satisfiable and the conclusion holds, so the lemma is not vacuous by design.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.SideRun Erdos634.BaseBetaTargetCoord Erdos634.Draft.BRPFW4S7
  Erdos634.Draft.FluxCWitness99 Erdos634.Draft.FluxGridWitness

namespace Erdos634.Draft.BRPFW4

theorem beta44_pos : 0 < β44 := by
  rcases β44_mem.1.lt_or_eq with h | h
  · exact h
  · exfalso
    have : Real.cos β44 = 1 := by rw [← h]; simp
    rw [cos_β44] at this; norm_num at this

theorem model99_angle (j : Fin 3) : D99s.model.angleAt j = M99.angleAt j := by
  show cornerAngle (D99s.model.pts (j + 1)) (D99s.model.pts j) (D99s.model.pts (j + 2)) = _
  rw [model_pts, model_pts, model_pts]
  exact Erdos634.Draft.ThmDRun.angle_homothety _ _ _ (by norm_num) _ _ _

theorem hmodel99 : ∀ (i : Fin Tiling99.tiles.length) (j : Fin 3),
    cornerAngle ((D99s.tile i).pts (j + 1)) ((D99s.tile i).pts j) ((D99s.tile i).pts (j + 2))
      ∈ ({α44, β44, 2 * α44 + β44} : Finset ℝ) := by
  intro i j
  have hp := Erdos634.Draft.B633NC.congr_angle_perm (D99s.tiles_congruent i)
  have hmem : (D99s.tile i).angleAt j ∈ [D99s.model.angleAt 0, D99s.model.angleAt 1, D99s.model.angleAt 2] := by
    rw [← hp.mem_iff]
    fin_cases j <;> simp
  rw [model99_angle, model99_angle, model99_angle, m99_angle0, m99_angle1, m99_angle2] at hmem
  have : (D99s.tile i).angleAt j = cornerAngle ((D99s.tile i).pts (j + 1)) ((D99s.tile i).pts j) ((D99s.tile i).pts (j + 2)) := rfl
  rw [← this]
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem no_alpha_corner99 (k : Fin 3) (hk : D99s.target.angleAt k = β44) (i : Fin Tiling99.tiles.length) :
    (D99s.tile i).localAngle (D99s.target.pts k) ≠ α44 :=
  no_alpha_at_beta_corner D99s rfl three_α_two_β α44_irr alpha_pos beta44_pos hmodel99 k hk i

theorem endW_D99s : L34EndW D99s 2 1 (mkPt 0 0) eU := by
  intro i₀ E W hV hd hE hα
  exfalso
  have hang : D99s.target.angleAt 0 = β44 := by rw [target_angleAt]; exact t99_angle0
  apply no_alpha_corner99 0 hang i₀
  rw [D99s_target0, ← alphaT_eq]
  exact hα

theorem endE_D99s : L34EndE D99s 2 1 (mkPt 0 0) eU 33 := by
  intro i₀ E W hV hd hE hα
  exfalso
  have hP : mkPt 0 0 + (33 : ℝ) • eU = D99s.target.pts 1 := by
    rw [D99s_target1]; apply s7_ext <;> simp [eU, mkPt]
  have hang : D99s.target.angleAt 1 = β44 := by rw [target_angleAt]; exact t99_angle1
  apply no_alpha_corner99 1 hang i₀
  rw [← hP, ← alphaT_eq]
  exact hα

theorem L34_hyps_D99s : L34Hyp D99s 2 1 (mkPt 0 0) eU 33 ∧ L34EndW D99s 2 1 (mkPt 0 0) eU ∧
    L34EndE D99s 2 1 (mkPt 0 0) eU 33 :=
  ⟨l34Hyp_witness, endW_D99s, endE_D99s⟩

/-- a tile with the vertices of `gen_crun` has its `c` edge on the base, third vertex above -/
theorem hasV_gen {N : ℕ} {D : CongruentDissection N} {t : Fin N} {x : ℝ} (h0 : (D.tile t).pts 0 = mkPt x 0)
    (h1 : (D.tile t).pts 1 = mkPt (x + 4) 0) (h2 : (D.tile t).pts 2 = mkPt (x + 21 / 8) (3 * s15 / 8)) :
    HasV D t (mkPt x 0) (mkPt (x + 4) 0) (mkPt (x + 21 / 8) (3 * s15 / 8)) := by
  rw [← h0, ← h1, ← h2]
  exact ⟨0, 1, 2, by decide, by decide, by decide, rfl, rfl, rfl⟩

theorem run2_D99s : CRunT D99s (((2 : ℕ) : ℝ) ^ 2) (mkPt 25 0) eU 2 (fun i => if i = 0 then i17 else i19) := by
  have h17 := hasV_gen t17_0 t17_1 t17_2
  have h19 := hasV_gen t19_0 t19_1 t19_2
  have hs := s15_pos
  intro i hi
  have hi' : i = 0 ∨ i = 1 := by omega
  rcases hi' with rfl | rfl
  · refine ⟨mkPt (25 + 21 / 8) (3 * s15 / 8), ?_, ?_⟩
    · have hU : mkPt 25 0 + ((((0 : ℕ) : ℝ)) * (((2 : ℕ) : ℝ) ^ 2)) • eU = mkPt 25 0 := by
        apply s7_ext <;> simp [eU, mkPt]
      have hV : mkPt 25 0 + ((((0 : ℕ) : ℝ) + 1) * (((2 : ℕ) : ℝ) ^ 2)) • eU = mkPt (25 + 4) 0 := by
        apply s7_ext <;> simp [eU, mkPt] <;> norm_num
      simp only [if_true]
      rw [hU, hV]; exact h17
    · unfold cross eU; simp [mkPt]; positivity
  · refine ⟨mkPt (29 + 21 / 8) (3 * s15 / 8), ?_, ?_⟩
    · have hU : mkPt 25 0 + ((((1 : ℕ) : ℝ)) * (((2 : ℕ) : ℝ) ^ 2)) • eU = mkPt 29 0 := by
        apply s7_ext <;> simp [eU, mkPt] <;> norm_num
      have hV : mkPt 25 0 + ((((1 : ℕ) : ℝ) + 1) * (((2 : ℕ) : ℝ) ^ 2)) • eU = mkPt (29 + 4) 0 := by
        apply s7_ext <;> simp [eU, mkPt] <;> norm_num
      simp only [one_ne_zero, if_false]
      rw [hU, hV]; exact h19
    · unfold cross eU; simp [mkPt]; positivity

theorem L34_conclusion_D99s : ∃ (u : ℝ) (n : ℕ), 0 ≤ u ∧ u + (n : ℝ) * ((2 : ℕ) : ℝ) ^ 2 ≤ 33 ∧ 2 ≤ n ∧
    CRun D99s (((2 : ℕ) : ℝ) ^ 2) (mkPt 0 0 + u • eU) eU n := by
  refine ⟨25, 2, by norm_num, by norm_num, le_refl 2, ?_⟩
  have hU : mkPt 0 0 + (25 : ℝ) • eU = mkPt 25 0 := by apply s7_ext <;> simp [eU, mkPt]
  rw [hU]
  exact ⟨_, run2_D99s⟩

/-- the full witness: every hypothesis of `PrintedL34` holds on `D99s` and its conclusion holds -/
theorem L34_witness_D99s : (L34Hyp D99s 2 1 (mkPt 0 0) eU 33 ∧ L34EndW D99s 2 1 (mkPt 0 0) eU ∧ L34EndE D99s 2 1 (mkPt 0 0) eU 33) ∧
    ∃ (u : ℝ) (n : ℕ), 0 ≤ u ∧ u + (n : ℝ) * ((2 : ℕ) : ℝ) ^ 2 ≤ 33 ∧ 2 ≤ n ∧
      CRun D99s (((2 : ℕ) : ℝ) ^ 2) (mkPt 0 0 + u • eU) eU n :=
  ⟨L34_hyps_D99s, L34_conclusion_D99s⟩

/-- `PrintedL34` (from Case 3) applied to the real instance -/
theorem L34_applied_D99s (H3 : L34Case3) : ∃ (u : ℝ) (n : ℕ), 0 ≤ u ∧ u + (n : ℝ) * ((2 : ℕ) : ℝ) ^ 2 ≤ 33 ∧ 2 ≤ n ∧
    CRun D99s (((2 : ℕ) : ℝ) ^ 2) (mkPt 0 0 + u • eU) eU n := by
  obtain ⟨hy, hW, hE⟩ := L34_hyps_D99s
  obtain ⟨hs, hirr', hng, he, hP0, hP1, hL, hn⟩ := hy
  have := printedL34_of_case3 H3 _ D99s 2 1 (mkPt 0 0) eU 33 (by norm_num) (by norm_num) (by norm_num) hs hirr' hng he hP0 hP1 hL hn hW hE
  simpa using this

end Erdos634.Draft.BRPFW4

#print axioms Erdos634.Draft.BRPFW4.no_alpha_at_beta_corner
#print axioms Erdos634.Draft.BRPFW4.L34_witness_D99s
#print axioms Erdos634.Draft.BRPFW4.L34_applied_D99s
