import Mathlib
import Erdos634.Draft.Wk84BP_Prime_RunsLong
import Erdos634.Draft.BRPFC
import Erdos634.Draft.BeesonFan10Wit35
import Erdos634.Draft.ThmDScale
import Erdos634.Draft.BeesonL71M
import Erdos634.Draft.LaczFormalBase
import Erdos634.VertexFigureReal

/-!
# Wk84L34: Beeson-Rosu Lemma 34 AS PRINTED (through M. Beeson's Lean proof), with a witness on a real tiling (2026-11-28)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.

**The proof is M. Beeson's.**  `Wk84BP_*.lean` are copies (header and import lines changed only) of the import closure of
`TriangleTiling/Prime/RunsLong.lean` from M. Beeson's `TriangleTilingPrimeLean` (commit
`7880520e81b39e48af61ebf59548ccccfe2d8371`, Apache-2.0), used with his permission and citation.  The paper is M. Beeson and G. Roșu,
*Tiling a triangle into a prime number of congruent triangles*; printed Lemma 34 is `lemma:longrun` there.

New here: the re-export `r_l34` and the witness / controls on the kernel-checked 44-tiling (scaled by 1/8, tile (2,3,4)), whose base
side satisfies the printed hypothesis vacuously (as the paper's own use on `AC`: no tile has its alpha angle at a base corner).

Printed Lemma 34: "Let S be a side of T such that whenever a tile R has its alpha angle at an end V of S and its c edge on S, some
other tile has a vertex at V and its a or c edge on the ray from V along the b edge of R.  Then S supports a run of at least k
consecutive c edges."  Standing assumptions of the section: `3 alpha + 2 beta = pi`, integer sides `(mk, k^2-m^2, k^2)`, `0<m<k`
coprime, no tile has its gamma angle at a vertex of `T` (`TriangleTiling.Prime.RunSetting`).
-/

open Erdos634.Geometry Erdos634.BeesonMap22a TriangleTiling TriangleTiling.Prime Erdos634.Realizable Erdos634.VertexFigureReal

noncomputable section

namespace Erdos634.Draft.Wk84L34

/-- **Beeson-Rosu Lemma 34** (printed form).  Statement and proof: M. Beeson, `TriangleTiling.Prime.longrun`
(repo TriangleTilingPrimeLean, file TriangleTiling/Prime/RunsLong.lean, commit 7880520e81b39e48af61ebf59548ccccfe2d8371);
paper: M. Beeson and G. Roșu.  `EndHyp` is the printed hypothesis on the side `j`; `run D j c n U I t` says that the tiles
`t 1, ..., t n` have consecutive edges of length `c` on side `j`. -/
theorem r_l34 {N : ℕ} {D : CongruentDissection N} {α β γ a b c : ℝ} {m k : ℤ}
    (hS : RunSetting D α β γ a b c m k) {j : Fin 3} (hyp : EndHyp D j α γ a c) :
    ∃ (n : ℕ) (U I : Plane) (t : ℕ → Fin N), k ≤ n ∧ Prime.run D j c n U I t :=
  longrun hS hyp

/-- A run on side `j` is no longer than the side: `n c <= |S|` (so `run` is not a vacuous predicate). -/
theorem run_le_side {N : ℕ} {D : CongruentDissection N} {j : Fin 3} {c : ℝ} (hc : 0 ≤ c) {n : ℕ} {U I : Plane} {t : ℕ → Fin N}
    (h : Prime.run D j c n U I t) : (n : ℝ) * c ≤ dist (D.target.pts j) (D.target.pts (j + 1)) := by
  obtain ⟨hI, hseg, -⟩ := h
  have h1 : U ∈ segment ℝ (D.target.pts j) (D.target.pts (j + 1)) := hseg (left_mem_segment ℝ _ _)
  have h2 : U + ((n : ℝ) * c) • I ∈ segment ℝ (D.target.pts j) (D.target.pts (j + 1)) := hseg (right_mem_segment ℝ _ _)
  have key : ∀ x ∈ segment ℝ (D.target.pts j) (D.target.pts (j + 1)), ∀ y ∈ segment ℝ (D.target.pts j) (D.target.pts (j + 1)),
      dist x y ≤ dist (D.target.pts j) (D.target.pts (j + 1)) := by
    intro x hx y hy
    rw [segment_eq_image_lineMap] at hx hy
    obtain ⟨s, hs, rfl⟩ := hx
    obtain ⟨r, hr, rfl⟩ := hy
    rw [dist_lineMap_lineMap]
    have : dist s r ≤ 1 := by
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [hs.1, hr.2], by linarith [hs.2, hr.1]⟩
    calc dist s r * dist (D.target.pts j) (D.target.pts (j + 1)) ≤ 1 * dist (D.target.pts j) (D.target.pts (j + 1)) :=
          mul_le_mul_of_nonneg_right this dist_nonneg
      _ = _ := one_mul _
  have := key _ h2 _ h1
  rwa [dist_eq_norm, add_sub_cancel_left, norm_smul, hI, mul_one, Real.norm_of_nonneg (by positivity)] at this

/-- The data of the 44-tiling scaled by `1/8`: tile `(2,3,4)`, base side `pts 0 -- pts 1` of length `22`, both base angles `beta`. -/
theorem data44 : ∃ D : CongruentDissection Tiling44.tiles.length,
    dist (D.model.pts 1) (D.model.pts 2) = 2 ∧ dist (D.model.pts 0) (D.model.pts 2) = 3 ∧
    dist (D.model.pts 0) (D.model.pts 1) = 4 ∧
    dist (D.target.pts 2) (D.target.pts 0) = 16 ∧ dist (D.target.pts 1) (D.target.pts 2) = 16 ∧
    dist (D.target.pts 0) (D.target.pts 1) = 22 := by
  set D0 := Erdos634.Tiling44Bridge.dissection with hD0
  obtain ⟨s01', s12', s20'⟩ := Erdos634.Tiling44Bridge.model_sides_exact
  have s01 : dist (D0.model.pts 0) (D0.model.pts 1) ^ 2 = 256 := s01'
  have s12 : dist (D0.model.pts 1) (D0.model.pts 2) ^ 2 = 576 := s12'
  have s20 : dist (D0.model.pts 2) (D0.model.pts 0) ^ 2 = 1024 := s20'
  set D := D0.relabelModel (Equiv.addRight (2 : Fin 3)) with hD
  have e1 : (1 + 2 : Fin 3) = 0 := by decide
  have e2 : (2 + 2 : Fin 3) = 1 := by decide
  have e3 : (0 + 2 : Fin 3) = 2 := by decide
  have sqv := @Erdos634.Draft.BeesonFan10.sq_to_val'
  have v01 : dist (D0.model.pts 0) (D0.model.pts 1) = 16 := sqv dist_nonneg (by norm_num) (by rw [s01]; norm_num)
  have v12 : dist (D0.model.pts 1) (D0.model.pts 2) = 24 := sqv dist_nonneg (by norm_num) (by rw [s12]; norm_num)
  have v20 : dist (D0.model.pts 2) (D0.model.pts 0) = 32 := sqv dist_nonneg (by norm_num) (by rw [s20]; norm_num)
  have v21 : dist (D0.model.pts 2) (D0.model.pts 1) = 24 := by rw [dist_comm]; exact v12
  have hDm : ∀ k, D.model.pts k = D0.model.pts (k + 2) := fun k => rfl
  have d12 : dist (D.model.pts 1) (D.model.pts 2) = 16 := by rw [hDm, hDm, e1, e2]; exact v01
  have d02 : dist (D.model.pts 0) (D.model.pts 2) = 24 := by rw [hDm, hDm, e3, e2]; exact v21
  have d01 : dist (D.model.pts 0) (D.model.pts 1) = 32 := by rw [hDm, hDm, e3, e1]; exact v20
  obtain ⟨t01, t12, t20⟩ := Erdos634.Tiling44Bridge.targetTri_sides
  have hT : D.target = Erdos634.Tiling44Bridge.targetTri := rfl
  have g01 : dist (D.target.pts 0) (D.target.pts 1) = 176 := by
    rw [hT]; exact sqv dist_nonneg (by norm_num) (by rw [t01]; norm_num)
  have g12 : dist (D.target.pts 1) (D.target.pts 2) = 128 := by
    rw [hT]; exact sqv dist_nonneg (by norm_num) (by rw [t12]; norm_num)
  have g20 : dist (D.target.pts 2) (D.target.pts 0) = 128 := by
    rw [hT]; exact sqv dist_nonneg (by norm_num) (by rw [t20]; norm_num)
  have hr : (1 / 8 : ℝ) ≠ 0 := by norm_num
  refine ⟨scaleDissection 0 (1 / 8) hr D, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [scaleDissection_model_pts, scaleDissection_model_pts, Erdos634.Realizable.homothetyEquiv_apply, Erdos634.Realizable.homothetyEquiv_apply, Erdos634.Realizable.dist_homothety, d12]; norm_num
  · rw [scaleDissection_model_pts, scaleDissection_model_pts, Erdos634.Realizable.homothetyEquiv_apply, Erdos634.Realizable.homothetyEquiv_apply, Erdos634.Realizable.dist_homothety, d02]; norm_num
  · rw [scaleDissection_model_pts, scaleDissection_model_pts, Erdos634.Realizable.homothetyEquiv_apply, Erdos634.Realizable.homothetyEquiv_apply, Erdos634.Realizable.dist_homothety, d01]; norm_num
  · rw [scaleDissection_target_pts, scaleDissection_target_pts, Erdos634.Realizable.homothetyEquiv_apply, Erdos634.Realizable.homothetyEquiv_apply, Erdos634.Realizable.dist_homothety, g20]; norm_num
  · rw [scaleDissection_target_pts, scaleDissection_target_pts, Erdos634.Realizable.homothetyEquiv_apply, Erdos634.Realizable.homothetyEquiv_apply, Erdos634.Realizable.dist_homothety, g12]; norm_num
  · rw [scaleDissection_target_pts, scaleDissection_target_pts, Erdos634.Realizable.homothetyEquiv_apply, Erdos634.Realizable.homothetyEquiv_apply, Erdos634.Realizable.dist_homothety, g01]; norm_num

/-- **Witness**: every hypothesis of `r_l34` (the standing assumptions `RunSetting` with `(m,k) = (1,2)`, tile `(2,3,4)`, and the
printed hypothesis `EndHyp` on the base side `j = 0`) holds on the kernel-checked 44-tiling scaled by `1/8`; hence its base carries a
run of at least `2` consecutive `c` edges.  Also: no tile has its `alpha` angle at an end of the base, so `EndHyp` holds vacuously
there (as in the paper's use on `AC`). -/
theorem witness44 : ∃ (D : CongruentDissection Tiling44.tiles.length) (α β γ : ℝ),
    RunSetting D α β γ 2 3 4 1 2 ∧ EndHyp D 0 α γ 2 4 ∧
    (∃ (n : ℕ) (U I : Plane) (t : ℕ → Fin Tiling44.tiles.length), (2 : ℤ) ≤ n ∧ Prime.run D 0 4 n U I t) ∧
    (∀ (n : ℕ) (U I : Plane) (t : ℕ → Fin Tiling44.tiles.length), Prime.run D 0 4 n U I t → n ≤ 5) ∧
    (¬ ∀ (j : Fin 3) (i : Fin Tiling44.tiles.length) (l : Fin 3),
      (D.tile i).pts l = D.target.pts j → (D.tile i).angleAt l ≠ β) := by
  obtain ⟨D, d12, d02, d01, g20, g12, g01⟩ := data44
  have mne : ∀ x y : Fin 3, x ≠ y → D.model.pts x ≠ D.model.pts y := fun x y h hh => h (D.model.indep.injective hh)
  have tne : ∀ x y : Fin 3, x ≠ y → D.target.pts x ≠ D.target.pts y := fun x y h hh => h (D.target.indep.injective hh)
  set α := D.model.angleAt 0 with hα
  set β := D.model.angleAt 1 with hβ
  set γ := D.model.angleAt 2 with hγ
  have e00 : (0 : Fin 3) + 1 = 1 := by decide
  have e01 : (0 : Fin 3) + 2 = 2 := by decide
  have e10 : (1 : Fin 3) + 1 = 2 := by decide
  have e11 : (1 : Fin 3) + 2 = 0 := by decide
  have e20 : (2 : Fin 3) + 1 = 0 := by decide
  have e21 : (2 : Fin 3) + 2 = 1 := by decide
  have eα : α = cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) := by
    rw [hα]; unfold Tri.angleAt; rw [e00, e01]
  have eβ : β = cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) := by
    rw [hβ]; unfold Tri.angleAt; rw [e10, e11]
  have cosα : Real.cos α = 7 / 8 := by
    have := Erdos634.Draft.BeesonFan10.cos_corner' (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) (mne 1 0 (by decide)) (mne 2 0 (by decide))
    rw [← eα, dist_comm (D.model.pts 1) (D.model.pts 0), d01, dist_comm (D.model.pts 2) (D.model.pts 0), d02, d12] at this
    linarith
  have cosβ : Real.cos β = 11 / 16 := by
    have := Erdos634.Draft.BeesonFan10.cos_corner' (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) (mne 2 1 (by decide)) (mne 0 1 (by decide))
    rw [← eβ, dist_comm (D.model.pts 2) (D.model.pts 1), d12, d01, dist_comm (D.model.pts 2) (D.model.pts 0), d02] at this
    linarith
  have hpi := Real.pi_pos
  have rng : ∀ x y z : Plane, 0 ≤ cornerAngle x y z ∧ cornerAngle x y z ≤ Real.pi :=
    fun x y z => ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
  have αr : 0 ≤ α ∧ α ≤ Real.pi := by rw [eα]; exact rng _ _ _
  have βr : 0 ≤ β ∧ β ≤ Real.pi := by rw [eβ]; exact rng _ _ _
  have αlt : α < Real.pi / 3 := by
    by_contra h; push Not at h
    have := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) αr.2 h
    rw [Real.cos_pi_div_three, cosα] at this; norm_num at this
  have βlt : β < Real.pi / 2 := by
    by_contra h; push Not at h
    have := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) βr.2 h
    rw [Real.cos_pi_div_two, cosβ] at this; norm_num at this
  have rel : 3 * α + 2 * β = Real.pi := by
    have c3 : Real.cos (3 * α) = 7 / 128 := by rw [Real.cos_three_mul, cosα]; norm_num
    have c2 : Real.cos (Real.pi - 2 * β) = 7 / 128 := by rw [Real.cos_pi_sub, Real.cos_two_mul, cosβ]; norm_num
    have := Real.injOn_cos ⟨by linarith [αr.1], by linarith⟩ ⟨by linarith, by linarith [βr.1]⟩ (c3.trans c2.symm)
    linarith
  have αltβ : α < β := by
    by_contra h; push Not at h
    have := Real.cos_le_cos_of_nonneg_of_le_pi βr.1 αr.2 h
    rw [cosα, cosβ] at this; norm_num at this
  have βlt2 : β < 2 * α := by
    by_contra h; push Not at h
    have := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [αr.1]) βr.2 h
    rw [Real.cos_two_mul, cosα, cosβ] at this; norm_num at this
  have sum3 : α + β + γ = Real.pi := Erdos634.Draft.LaczFormal.angleAt_sum D.model
  have αpos : 0 < α := by linarith
  have tile : ThreeAlpha.TileSides D α β γ 2 3 4 := by
    refine ⟨1, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · show dist (D.model.pts (0 + 1)) (D.model.pts (0 + 2)) = 2
      rw [e00, e01]; exact d12
    · show dist (D.model.pts (1 + 1)) (D.model.pts (1 + 2)) = 3
      rw [e10, e11, dist_comm]; exact d02
    · show dist (D.model.pts (2 + 1)) (D.model.pts (2 + 2)) = 4
      rw [e20, e21]; exact d01
  -- target angles
  set A0 := cornerAngle (D.target.pts 1) (D.target.pts 0) (D.target.pts 2) with hA0
  set A1 := cornerAngle (D.target.pts 2) (D.target.pts 1) (D.target.pts 0) with hA1
  set A2 := cornerAngle (D.target.pts 0) (D.target.pts 2) (D.target.pts 1) with hA2
  have cA1 : Real.cos A1 = 11 / 16 := by
    have := Erdos634.Draft.BeesonFan10.cos_corner' (D.target.pts 2) (D.target.pts 1) (D.target.pts 0) (tne 2 1 (by decide)) (tne 0 1 (by decide))
    rw [← hA1, dist_comm (D.target.pts 2) (D.target.pts 1), g12, g20, g01] at this
    linarith
  have cA0 : Real.cos A0 = 11 / 16 := by
    have := Erdos634.Draft.BeesonFan10.cos_corner' (D.target.pts 1) (D.target.pts 0) (D.target.pts 2) (tne 1 0 (by decide)) (tne 2 0 (by decide))
    rw [← hA0, dist_comm (D.target.pts 1) (D.target.pts 0), g01, g20, g12] at this
    linarith
  have A1β : A1 = β := Real.injOn_cos (rng _ _ _) ⟨βr.1, βr.2⟩ (cA1.trans cosβ.symm)
  have A0β : A0 = β := Real.injOn_cos (rng _ _ _) ⟨βr.1, βr.2⟩ (cA0.trans cosβ.symm)
  have A2v : A2 = 3 * α := by
    have h : D.target.angleAt 0 + D.target.angleAt 1 + D.target.angleAt 2 = Real.pi := Erdos634.Draft.LaczFormal.angleAt_sum D.target
    unfold Tri.angleAt at h
    rw [e00, e01, e10, e11, e20, e21, ← hA0, ← hA1, ← hA2, A0β, A1β] at h
    linarith
  have corner : ∀ j : Fin 3, cornerAngle (D.target.pts (j + 1)) (D.target.pts j) (D.target.pts (j + 2)) < γ := by
    intro j
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    rcases hj with rfl | rfl | rfl
    · rw [e00, e01, ← hA0, A0β]; linarith
    · rw [e10, e11, ← hA1, A1β]; linarith
    · rw [e20, e21, ← hA2, A2v]; linarith
  have haslocal : ∀ (i : Fin Tiling44.tiles.length) (V : Plane) (θ : ℝ), HasAngle D i V θ → (D.tile i).localAngle V = θ := by
    rintro i V θ ⟨l, hl, hθ⟩
    rw [← hl, Tri.localAngle_vertex]
    exact hθ
  have noγ : ∀ (j : Fin 3) (i : Fin Tiling44.tiles.length) (l : Fin 3),
      (D.tile i).pts l = D.target.pts j → (D.tile i).angleAt l ≠ γ := by
    intro j i l hl hang
    have h1 := haslocal i _ γ ⟨l, hl, hang⟩
    have h2 := Erdos634.Geometry.Dissection.localAngle_le_corner D.toDissection i j
    have h3 := corner j
    rw [h1] at h2
    linarith
  have hS : RunSetting D α β γ 2 3 4 1 2 :=
    { tile := tile, rel := rel, hm := by norm_num, hmk := by norm_num, cop := isCoprime_one_left,
      ha := by norm_num, hb := by norm_num, hc := by norm_num, noγ := noγ }
  have mAge : ∀ g : Fin 3, α ≤ mA D g := by
    intro g
    have hg : g = 0 ∨ g = 1 ∨ g = 2 := by fin_cases g <;> simp
    have m0 : mA D 0 = α := rfl
    have m1 : mA D 1 = β := rfl
    have m2 : mA D 2 = γ := rfl
    rcases hg with rfl | rfl | rfl
    · rw [m0]
    · rw [m1]; linarith
    · rw [m2]; linarith
  have noα : ∀ j : Fin 3, (j = 0 ∨ j = 1) → ∀ R : Fin Tiling44.tiles.length, ¬ HasAngle D R (D.target.pts j) α := by
    intro j hj R hR
    have hsum := Erdos634.VertexFigureReal.corner_angle_sum D.toDissection j
    have hcor : cornerAngle (D.target.pts (j + 1)) (D.target.pts j) (D.target.pts (j + 2)) = β := by
      rcases hj with rfl | rfl
      · rw [e00, e01, ← hA0, A0β]
      · rw [e10, e11, ← hA1, A1β]
    rw [hcor] at hsum
    have hR' : (D.tile R).localAngle (D.target.pts j) = α := haslocal R _ α hR
    have hsplit := Finset.add_sum_erase Finset.univ (fun i => (D.tile i).localAngle (D.target.pts j)) (Finset.mem_univ R)
    have hrest : ∑ i ∈ Finset.univ.erase R, (D.tile i).localAngle (D.target.pts j) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      by_contra hne
      have hpos : 0 < (D.tile i).localAngle (D.target.pts j) :=
        lt_of_le_of_ne ((D.tile i).localAngle_nonneg _) (Ne.symm hne)
      have hle : (D.tile i).localAngle (D.target.pts j) ≤ β - α := by
        have h1 := Finset.single_le_sum (f := fun i => (D.tile i).localAngle (D.target.pts j))
          (fun x _ => (D.tile x).localAngle_nonneg _) hi
        have h2 : (D.tile R).localAngle (D.target.pts j) +
            ∑ i ∈ Finset.univ.erase R, (D.tile i).localAngle (D.target.pts j) = β := by
          rw [hsplit]; exact hsum
        linarith
      obtain ⟨-, g, hg⟩ := Erdos634.Draft.BeesonL71.tile_class D i (D.target.pts j) hpos (by linarith)
      have := mAge g
      linarith
    have h2 : (D.tile R).localAngle (D.target.pts j) +
        ∑ i ∈ Finset.univ.erase R, (D.tile i).localAngle (D.target.pts j) = β := by
      rw [hsplit]; exact hsum
    rw [hR', hrest] at h2
    linarith
  have hE : EndHyp D 0 α γ 2 4 := by
    intro R V P W hV hα' _ _ _ _
    exfalso
    rcases hV with rfl | rfl
    · exact noα 0 (Or.inl rfl) R hα'
    · exact noα (0 + 1) (Or.inr e00) R hα'
  refine ⟨D, α, β, γ, hS, hE, r_l34 hS hE, ?_, ?_⟩
  · intro n U I t hrun
    have h := run_le_side (by norm_num : (0 : ℝ) ≤ 4) hrun
    rw [e00, g01] at h
    by_contra hn
    have : (6 : ℝ) ≤ n := by exact_mod_cast (show 6 ≤ n by omega)
    linarith
  · -- control: with `beta` in place of `gamma` the clause `noγ` is false (a tile has its `beta` angle at the base corner `pts 0`)
    intro hno
    have hsum := Erdos634.VertexFigureReal.corner_angle_sum D.toDissection 0
    rw [e00, e01, ← hA0, A0β] at hsum
    obtain ⟨i, -, hi⟩ : ∃ i ∈ (Finset.univ : Finset (Fin Tiling44.tiles.length)),
        (D.tile i).localAngle (D.target.pts 0) ≠ 0 := by
      apply Finset.exists_ne_zero_of_sum_ne_zero
      rw [hsum]; linarith
    have hpos : 0 < (D.tile i).localAngle (D.target.pts 0) :=
      lt_of_le_of_ne ((D.tile i).localAngle_nonneg _) (Ne.symm hi)
    have hle : (D.tile i).localAngle (D.target.pts 0) ≤ β := by
      rw [← hsum]
      exact Finset.single_le_sum (f := fun i => (D.tile i).localAngle (D.target.pts 0))
        (fun x _ => (D.tile x).localAngle_nonneg _) (Finset.mem_univ i)
    obtain ⟨⟨k, hk⟩, g, hg⟩ := Erdos634.Draft.BeesonL71.tile_class D i (D.target.pts 0) hpos (by linarith)
    have hang : (D.tile i).angleAt k = (D.tile i).localAngle (D.target.pts 0) := by
      rw [← hk, Tri.localAngle_vertex]; rfl
    have hne : (D.tile i).angleAt k ≠ α := fun h => noα 0 (Or.inl rfl) i ⟨k, hk, h⟩
    have hg' : g = 0 ∨ g = 1 ∨ g = 2 := by fin_cases g <;> simp
    have m0 : mA D 0 = α := rfl
    have m1 : mA D 1 = β := rfl
    have m2 : mA D 2 = γ := rfl
    rcases hg' with rfl | rfl | rfl
    · exact hne (by rw [hang, hg, m0])
    · exact hno 0 i k hk (by rw [hang, hg, m1])
    · rw [hg, m2] at hle; linarith

end Erdos634.Draft.Wk84L34

#print axioms Erdos634.Draft.Wk84L34.r_l34
#print axioms Erdos634.Draft.Wk84L34.witness44
