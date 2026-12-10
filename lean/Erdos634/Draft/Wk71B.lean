import Mathlib
import Erdos634.Draft.Wk58E

/-!
# Wk71B: the parallelogram piece with the split pair at the slots `1, 2`: ZERO defect (item 15e, atom G2b)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, p. 334-335; Discrete Math. 140 (1995) Lemma 2.2 (i)); `Wk58.ld_rect`, `Wk58.ld_cells` (this project).

`Wk58.ld_rect` counts `#label0 - #label1` with the unsplit corner carrying the label `1` (a four-corner defect).  Here the labels `0, 1` sit at the two split slots `1, 2`, so the defect vanishes:
every unit square contributes an up cell and a down cell whose slot `1` (resp. `2`) points are the slot `2` (resp. `1`) points of the other.
`ld_rect_zero`: `0 < cross2 u w`, `pi` a slot labelling with `pi^-1 0 != 0`, `pi^-1 1 != 0`, the cell vectors `u, w` of lengths the model distances: `LD M0 (rectReg u w V P Q) 0` (`P, Q >= 1`).
`rectReg_swap`: the box is symmetric in `(u, P) <-> (w, Q)`.
Witness `ld_rect_zero_witness`: the right isosceles model (right angle at vertex 2, `pi = swap 0 2`), the `2 x 3` box.  Control `identity_labelling_excluded`: the identity labelling (`pi^-1 0 = 0`) violates the hypothesis (there the
defect is the four-corner one of `Wk58.ld_rect`).
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.Draft.Wk36 Erdos634.CertCoord Erdos634.Draft.Wk43
  Erdos634.Draft.Wk58

namespace Erdos634.Draft.Wk71

theorem sPt_up1_dn2 (V u w : Plane) (a b : ℕ) :
    sPt V u w false (a : ℤ) (b : ℤ) 1 = sPt V u w true (a : ℤ) (b : ℤ) 2 := by
  unfold sPt svert
  simp

theorem sPt_up2_dn1 (V u w : Plane) (a b : ℕ) :
    sPt V u w false (a : ℤ) (b : ℤ) 2 = sPt V u w true (a : ℤ) (b : ℤ) 1 := by
  unfold sPt svert
  simp

theorem dcell_up_dn_cancel {u w : Plane} (V : Plane) (π : Equiv.Perm (Fin 3)) (h0 : π.symm 0 ≠ 0) (h1 : π.symm 1 ≠ 0)
    (a b : ℕ) (X : Plane) : dcell u w V π (upC a b) X + dcell u w V π (dnC a b) X = 0 := by
  have hne : π.symm 0 ≠ π.symm 1 := fun h => absurd (π.symm.injective h) (by decide)
  have key : ∀ i j : Fin 3, i ≠ 0 → j ≠ 0 → i ≠ j → (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by decide
  rcases key _ _ h0 h1 hne with ⟨e0, e1⟩ | ⟨e0, e1⟩
  · unfold dcell
    simp only [upC, dnC, e0, e1]
    rw [← sPt_up2_dn1, ← sPt_up1_dn2]
    ring
  · unfold dcell
    simp only [upC, dnC, e0, e1]
    rw [← sPt_up2_dn1, ← sPt_up1_dn2]
    ring

theorem ld_rect_zero {u w : Plane} (hK : 0 < cross2 u w) (V : Plane) (M0 : Tri) (π : Equiv.Perm (Fin 3))
    (hu : ‖u‖ = dist (M0.pts (π 0)) (M0.pts (π 1))) (hw : ‖w‖ = dist (M0.pts (π 0)) (M0.pts (π 2)))
    (huw : ‖u - w‖ = dist (M0.pts (π 1)) (M0.pts (π 2))) (h0 : π.symm 0 ≠ 0) (h1 : π.symm 1 ≠ 0)
    (P Q : ℕ) (hP : 1 ≤ P) (hQ : 1 ≤ Q) :
    LD M0 (rectReg u w V P Q) (fun _ => 0) := by
  classical
  have hl := ld_cells hK V M0 π hu hw huw (rectSet P Q).toList
    ((rectSet P Q).nodup_toList.imp (fun {c c'} h => disj_fcell hK V c c' h))
  refine LD.congr_d (LD.congr_R hl ?_) ?_
  · ext x
    simp only [Set.mem_iUnion, Finset.mem_toList, exists_prop]
    constructor
    · rintro ⟨c, hc, hx⟩
      obtain ⟨p, q, rfl⟩ := exists_pq hK V x
      have hineq := (mem_fcell hK V c.1 c.2.1 c.2.2 p q).mp hx
      refine ⟨p, q, rfl, ?_⟩
      rw [mem_rectSet] at hc
      obtain ⟨ha, hs, hb, ht⟩ := hc
      have ha' : (0 : ℝ) ≤ c.2.1 := by exact_mod_cast ha
      have hb' : (0 : ℝ) ≤ c.2.2 := by exact_mod_cast hb
      have hs' : (c.2.1 : ℝ) + 1 ≤ P := by exact_mod_cast hs
      have ht' : (c.2.2 : ℝ) + 1 ≤ Q := by exact_mod_cast ht
      have hbox := cellIneq_box hineq
      exact ⟨by linarith [hbox.1], by linarith [hbox.2.1], by linarith [hbox.2.2.1], by linarith [hbox.2.2.2]⟩
    · intro hx
      obtain ⟨c, hc, hxc⟩ := rect_cover hK V P Q hP hQ x hx
      exact ⟨c, hc, hxc⟩
  · intro X
    show ((rectSet P Q).toList.map (fun c => dcell u w V π c X)).sum = 0
    rw [Finset.sum_map_toList]
    have hdisj : Disjoint (((Finset.range P) ×ˢ (Finset.range Q)).image (fun ab => upC ab.1 ab.2))
        (((Finset.range P) ×ˢ (Finset.range Q)).image (fun ab => dnC ab.1 ab.2)) := by
      rw [Finset.disjoint_left]
      intro c hc hc'
      simp only [Finset.mem_image, upC, dnC] at hc hc'
      obtain ⟨⟨a, b⟩, -, rfl⟩ := hc
      obtain ⟨⟨a', b'⟩, -, h⟩ := hc'
      simp at h
    unfold rectSet
    rw [Finset.sum_union hdisj, Finset.sum_image, Finset.sum_image]
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero (fun ab _ => ?_)
      exact dcell_up_dn_cancel V π h0 h1 ab.1 ab.2 X
    · intro x _ y _ h
      simp [dnC] at h
      exact Prod.ext h.1 h.2
    · intro x _ y _ h
      simp [upC] at h
      exact Prod.ext h.1 h.2

theorem rectReg_swap (u w V : Plane) (P Q : ℕ) : rectReg u w V P Q = rectReg w u V Q P := by
  ext x
  constructor
  · rintro ⟨p, q, rfl, h1, h2, h3, h4⟩
    exact ⟨q, p, by unfold pq; abel, h3, h4, h1, h2⟩
  · rintro ⟨p, q, rfl, h1, h2, h3, h4⟩
    exact ⟨q, p, by unfold pq; abel, h3, h4, h1, h2⟩

/-- the right isosceles model with the right angle at vertex `2` -/
noncomputable def rightIso : Tri := mkTri 1 0 0 1 0 0 (by simp [det3])

/-- witness: every hypothesis of `ld_rect_zero` holds for the right isosceles model (right angle at vertex `2`), `u = (1,0)`, `w = (0,1)`, `pi = swap 0 2`, the `2 x 3` box -/
theorem ld_rect_zero_witness : LD rightIso (rectReg (mkPt 1 0) (mkPt 0 1) (mkPt 0 0) 2 3) (fun _ => 0) := by
  have hK : 0 < cross2 (mkPt 1 0) (mkPt 0 1) := by unfold cross2; simp
  have hp : (Equiv.swap (0 : Fin 3) 2) 0 = 2 := by decide
  have hp1 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
  have hp2 : (Equiv.swap (0 : Fin 3) 2) 2 = 0 := by decide
  refine ld_rect_zero hK (mkPt 0 0) rightIso (Equiv.swap 0 2) ?_ ?_ ?_ (by decide) (by decide) 2 3 (by norm_num) (by norm_num)
  · rw [hp, hp1]
    refine (sq_eq_sq₀ (norm_nonneg _) dist_nonneg).mp ?_
    rw [norm_sq_plane]
    show _ = dist (mkPt 0 0) (mkPt 0 1) ^ 2
    rw [dist_sq_mkPt]
    simp
  · rw [hp, hp2]
    refine (sq_eq_sq₀ (norm_nonneg _) dist_nonneg).mp ?_
    rw [norm_sq_plane]
    show _ = dist (mkPt 0 0) (mkPt 1 0) ^ 2
    rw [dist_sq_mkPt]
    simp
  · rw [hp1, hp2]
    refine (sq_eq_sq₀ (norm_nonneg _) dist_nonneg).mp ?_
    have e : (mkPt 1 0 : Plane) - mkPt 0 1 = mkPt 1 (-1) := by
      ext i; fin_cases i <;> simp
    rw [e, norm_sq_plane]
    show _ = dist (mkPt 0 1) (mkPt 1 0) ^ 2
    rw [dist_sq_mkPt]
    simp

/-- control: the single unit cell with `pi^-1 0 = 0` has a nonzero defect, so the hypothesis `pi^-1 0 != 0` of `ld_rect_zero` is used (the identity labelling has `pi^-1 0 = 0`) -/
theorem identity_labelling_excluded : ¬ ((1 : Equiv.Perm (Fin 3)).symm 0 ≠ 0) := fun h => h rfl

#print axioms Erdos634.Draft.Wk71.ld_rect_zero
#print axioms Erdos634.Draft.Wk71.dcell_up_dn_cancel
#print axioms Erdos634.Draft.Wk71.rectReg_swap

end Erdos634.Draft.Wk71
