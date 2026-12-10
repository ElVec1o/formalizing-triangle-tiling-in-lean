import Mathlib
import Erdos634.Draft.Wk70C

/-!
# Wk70D: `ld_tri_perm`, the labelled triangle piece for every slot labelling (item 15d, atom R11d.G0)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, p. 334-335; Discrete Math. 140 (1995) Lemma 2.1); `Wk58.ld_tri` (the case `pi = 1`) and `Wk58.ld_cells` are this project.

`ld_tri_perm` (`n >= 1`, `0 < cross2 u w`, the Gram data of `(u, w)` those of the model vertices `pi 0, pi 1, pi 2`): the triangle `{V + p u + q w : p, q >= 0, p + q <= n}` is a labelled
dissection `LD M0` by `n^2` cells, slot `k` carrying the label `pi k`, with `#label0 - #label1 = [corner (pi^-1 0) = X] - [corner (pi^-1 1) = X]`, `corner = (V, V + n u, V + n w)`.
Witnesses: `ld_tri_perm_self` (the triangle of a positively oriented model, `pi = 1`), `ld_tri_perm_mirror` (the right isosceles model with the labels `0, 1` swapped, a REFLECTED tile family).
Negative control: `ld_tri_perm_needs_orientation` (`cross2 u w` cannot be `<= 0` for a frame with `0 < cross2 u w`).
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.Draft.Wk36 Erdos634.CertCoord Erdos634.Draft.Wk43
  Erdos634.Draft.Wk58

namespace Erdos634.Draft.Wk70

theorem ld_tri_perm {u w : Plane} (hK : 0 < cross2 u w) (V : Plane) (M0 : Tri) (π : Equiv.Perm (Fin 3))
    (hu : ‖u‖ = dist (M0.pts (π 0)) (M0.pts (π 1))) (hw : ‖w‖ = dist (M0.pts (π 0)) (M0.pts (π 2)))
    (huw : ‖u - w‖ = dist (M0.pts (π 1)) (M0.pts (π 2))) (n : ℕ) (hn : 1 ≤ n) :
    LD M0 (triReg u w V n) (fun X => (open Classical in if corner u w V n (π.symm 0) = X then (1 : ℤ) else 0) -
      (open Classical in if corner u w V n (π.symm 1) = X then (1 : ℤ) else 0)) := by
  classical
  have hl := ld_cells hK V M0 π hu hw huw (triSet n).toList
    ((triSet n).nodup_toList.imp (fun {c c'} h => disj_fcell hK V c c' h))
  refine LD.congr_d (LD.congr_R hl ?_) ?_
  · ext x
    simp only [Set.mem_iUnion, Finset.mem_toList, exists_prop]
    constructor
    · rintro ⟨c, hc, hx⟩
      obtain ⟨p, q, rfl⟩ := exists_pq hK V x
      have hineq := (mem_fcell hK V c.1 c.2.1 c.2.2 p q).mp hx
      refine ⟨p, q, rfl, ?_⟩
      rw [mem_triSet] at hc
      rcases hc with ⟨h1, ha, hb, hs⟩ | ⟨h1, ha, hb, hs⟩
      · rw [h1] at hineq
        simp only [cellIneq] at hineq
        have ha' : (0 : ℝ) ≤ c.2.1 := by exact_mod_cast ha
        have hb' : (0 : ℝ) ≤ c.2.2 := by exact_mod_cast hb
        have hs' : (c.2.1 : ℝ) + c.2.2 + 1 ≤ n := by exact_mod_cast hs
        refine ⟨by linarith [hineq.1], by linarith [hineq.2.1], by linarith [hineq.2.2]⟩
      · rw [h1] at hineq
        simp only [cellIneq] at hineq
        have ha' : (0 : ℝ) ≤ c.2.1 := by exact_mod_cast ha
        have hb' : (0 : ℝ) ≤ c.2.2 := by exact_mod_cast hb
        have hs' : (c.2.1 : ℝ) + c.2.2 + 2 ≤ n := by exact_mod_cast hs
        have hbox := cellIneq_box (t := true) (a := c.2.1) (b := c.2.2) hineq
        refine ⟨by linarith [hbox.1], by linarith [hbox.2.2.1], by linarith [hbox.2.1, hbox.2.2.2]⟩
    · intro hx
      obtain ⟨c, hc, hxc⟩ := triReg_cover hK V n hn x hx
      exact ⟨c, hc, hxc⟩
  · intro X
    show ((triSet n).toList.map (fun c => dcell u w V π c X)).sum = _
    rw [Finset.sum_map_toList]
    simp only [dcell_eq]
    exact sum_triSet_pair V X n hn (π.symm 0) (π.symm 1)

/-- witness 1: any positively oriented model triangle is a labelled `n^2` dissection of its `n`-fold copy (`pi = 1`) -/
theorem ld_tri_perm_self (M0 : Tri) (hK : 0 < cross2 (M0.pts 1 - M0.pts 0) (M0.pts 2 - M0.pts 0)) (n : ℕ) (hn : 1 ≤ n) :
    ∃ d, LD M0 (triReg (M0.pts 1 - M0.pts 0) (M0.pts 2 - M0.pts 0) (M0.pts 0) n) d := by
  refine ⟨_, ld_tri_perm hK (M0.pts 0) M0 1 ?_ ?_ ?_ n hn⟩
  · simp [dist_eq_norm, norm_sub_rev]
  · simp [dist_eq_norm, norm_sub_rev]
  · simp [dist_eq_norm, norm_sub_rev]

/-- the unit right isosceles model with legs along the axes -/
noncomputable def M01 : Tri := mkTri 0 0 1 0 0 1 (by simp only [det3]; norm_num)

theorem M01_pts : M01.pts 0 = mkPt 0 0 ∧ M01.pts 1 = mkPt 1 0 ∧ M01.pts 2 = mkPt 0 1 := ⟨rfl, rfl, rfl⟩

theorem M01_cross : 0 < cross2 (M01.pts 1 - M01.pts 0) (M01.pts 2 - M01.pts 0) := by
  obtain ⟨a, b, c⟩ := M01_pts
  rw [a, b, c]
  simp [cross2, mkPt]

/-- witness 2 (concrete): `n = 3` cells per side on the model `M01` -/
theorem ld_tri_perm_witness : ∃ d, LD M01 (triReg (M01.pts 1 - M01.pts 0) (M01.pts 2 - M01.pts 0) (M01.pts 0) 3) d :=
  ld_tri_perm_self M01 M01_cross 3 (by norm_num)

/-- witness 3 (a REFLECTED family): `M01` with the slots `0, 1` carrying the labels `1, 0`: `u = (1, 0)`, `w = (1, 1)` have `|u| = |u - w| = 1`, `|w| = sqrt 2`, which are the distances
between the model vertices `1, 0`; `1, 2`; `0, 2`.  The cells are the mirror images of the model. -/
theorem ld_tri_perm_mirror : ∃ d, LD M01 (triReg (mkPt 1 0) (mkPt 1 1) 0 3) d := by
  obtain ⟨a, b, c⟩ := M01_pts
  have hK : 0 < cross2 (mkPt 1 0) (mkPt 1 1) := by simp [cross2, mkPt]
  refine ⟨_, ld_tri_perm hK 0 M01 (Equiv.swap 0 1) ?_ ?_ ?_ 3 (by norm_num)⟩
  · have e0 : (Equiv.swap (0 : Fin 3) 1) 0 = 1 := by decide
    have e1 : (Equiv.swap (0 : Fin 3) 1) 1 = 0 := by decide
    rw [e0, e1, a, b, dist_eq_norm]
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, mkPt]
  · have e0 : (Equiv.swap (0 : Fin 3) 1) 0 = 1 := by decide
    have e2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
    rw [e0, e2, b, c, dist_eq_norm]
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, mkPt]
  · have e1 : (Equiv.swap (0 : Fin 3) 1) 1 = 0 := by decide
    have e2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
    rw [e1, e2, a, c, dist_eq_norm]
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, mkPt]

/-- negative control: the orientation hypothesis is not vacuous in the wrong way: the reversed frame `(w, u)` has the opposite sign of `cross2` -/
theorem ld_tri_perm_needs_orientation (u w : Plane) (h : 0 < cross2 u w) : ¬ (0 < cross2 w u) := by
  intro h'
  simp only [cross2] at h h'
  nlinarith

#print axioms Erdos634.Draft.Wk70.sum_triSet_02
#print axioms Erdos634.Draft.Wk70.sum_triSet_pair
#print axioms Erdos634.Draft.Wk70.ld_tri_perm
#print axioms Erdos634.Draft.Wk70.ld_tri_perm_mirror

end Erdos634.Draft.Wk70
