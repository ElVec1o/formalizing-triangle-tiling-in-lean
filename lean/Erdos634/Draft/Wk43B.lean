import Erdos634.Draft.Wk43A

/-!
# Wk43B: the three-tile fan of a unit lattice cell, regular, with tile data depending on `eps` only (DCG 48 (2012), Theorem 2.1 (viii) existence)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, p. 336: "We can decompose each of these triangles into three triangles of angles
alpha, beta, gamma. It is clear that we can label the acute angles of these triangles with alpha and beta in such a way that we obtain a regular tiling");
the fan is `Wk35.fanDiss` (the case `M = 3` of (vii)).

* `cellPoly_angle`: the three angles of a cell are equal.
* `cellDiss_data`: for every cell there is a `CongruentRegionDissection 3` of the cell carrier which is `RegularPQ`, whose model has `dist (pts 1) (pts 2) =
  dist (pts 2) (pts 0) = eps / sqrt 3` and angles `pi/6, pi/6, 2 pi/3` at the vertices `0, 1, 2`.
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.Wk36 Erdos634.Laczkovich9z3 Erdos634.RegionDissection
  Erdos634.TilePlacement Erdos634.Draft.Wk35

namespace Erdos634.Draft.Wk43

theorem cellPoly_angle {u w : Plane} {ε : ℝ} (F : Fr u w ε) (V0 : Plane) (t : Bool) (a b : ℤ) (i : Fin 3) :
    (cellPoly F V0 t a b).angle i = (cellPoly F V0 t a b).angle 0 := by
  set P := cellPoly F V0 t a b with hP
  have hs := cellPoly_side F V0 t a b
  have hd : ∀ j : Fin 3, dist (P.v j) (P.v (j + 1)) = ε := fun j => hs j
  have hpos := F.hε
  have e1 : ∀ i : Fin 3, i - 1 + 1 = i := fun i => sub_add_cancel i 1
  have e2 : ∀ i : Fin 3, i - 1 = i + 1 + 1 := by decide
  have key : ∀ i : Fin 3, dist (P.v (i - 1)) (P.v i) = ε ∧ dist (P.v i) (P.v (i + 1)) = ε ∧ dist (P.v (i - 1)) (P.v (i + 1)) = ε := by
    intro i
    refine ⟨?_, hd i, ?_⟩
    · have := hd (i - 1); rwa [e1] at this
    · rw [e2 i, dist_comm]; exact hd (i + 1)
  have ne : ∀ i : Fin 3, P.v (i - 1) ≠ P.v i ∧ P.v (i + 1) ≠ P.v i := by
    intro i
    obtain ⟨k1, k2, -⟩ := key i
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [h, dist_self] at k1; linarith
    · rw [h, dist_self] at k2; linarith
  unfold ConvPoly.angle cornerAngle
  obtain ⟨a1, a2, a3⟩ := key i
  obtain ⟨b1, b2, b3⟩ := key 0
  exact angle_of_sss (by rw [a1, b1]) (by rw [a2, b2]) (by rw [a3, b3]) (ne i).1 (ne i).2

theorem sq_eq_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 = y ^ 2) : x = y := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]

theorem cellDiss_data {u w : Plane} {ε : ℝ} (F : Fr u w ε) (V0 : Plane) (t : Bool) (a b : ℤ) :
    ∃ C : CongruentRegionDissection 3, C.region = (cellPoly F V0 t a b).carrier ∧ RegularPQ C ∧
      dist (C.model.pts 1) (C.model.pts 2) = ε / Real.sqrt 3 ∧ dist (C.model.pts 2) (C.model.pts 0) = ε / Real.sqrt 3 ∧
      angleAt C.model 0 = Real.pi / 6 ∧ angleAt C.model 1 = Real.pi / 6 ∧ angleAt C.model 2 = 2 * Real.pi / 3 := by
  set P := cellPoly F V0 t a b with hP
  obtain ⟨o0, o1, w0, w1, hw, hv⟩ := reg_struct P (fun i => by rw [cellPoly_side F, cellPoly_side F]) (cellPoly_angle F V0 t a b)
  have h3 : 3 ≤ 3 := le_refl 3
  have hρ : w0 ^ 2 + w1 ^ 2 = ε ^ 2 / 3 := by
    have hside : dist (P.v 0) (P.v 1) ^ 2 = ε ^ 2 := by
      have := cellPoly_side F V0 t a b 0
      unfold ConvPoly.side at this
      have e : (0 : Fin 3) + 1 = 1 := by decide
      rw [e] at this
      rw [this]
    have e0 := hv 0
    have e1 := hv 1
    simp only [Fin.val_zero, Fin.val_one] at e0 e1
    rw [e0, e1, dist_sq_mkPt] at hside
    have := sqd_F 3 o0 o1 w0 w1 0 1
    have hc : Real.cos (((1 : ℕ) : ℝ) * dd 3 - ((0 : ℕ) : ℝ) * dd 3) = -(1 / 2) := by
      have : ((1 : ℕ) : ℝ) * dd 3 - ((0 : ℕ) : ℝ) * dd 3 = 2 * Real.pi / 3 := by
        unfold dd; push_cast; ring
      rw [this]; exact cos_two_thirds
    rw [hc] at this
    nlinarith [this, hside]
  refine ⟨fanDiss h3 hw P hv, rfl, fanDiss_regular h3 hw P hv, ?_, ?_, ?_⟩
  · show dist (mkPt (FX 3 o0 w0 w1 (0 + 1)) (FY 3 o1 w0 w1 (0 + 1))) (mkPt o0 o1) = ε / Real.sqrt 3
    refine sq_eq_of_nonneg dist_nonneg (by have := F.hε; positivity) ?_
    rw [dist_sq_mkPt, div_pow, Real.sq_sqrt (by norm_num), ← hρ]
    exact norm_F 3 o0 o1 w0 w1 (0 + 1)
  · show dist (mkPt o0 o1) (mkPt (FX 3 o0 w0 w1 0) (FY 3 o1 w0 w1 0)) = ε / Real.sqrt 3
    refine sq_eq_of_nonneg dist_nonneg (by have := F.hε; positivity) ?_
    rw [dist_sq_mkPt, div_pow, Real.sq_sqrt (by norm_num), ← hρ]
    have := norm_F 3 o0 o1 w0 w1 0
    linarith
  · have a0 := fanTile_angles 3 o0 o1 w0 w1 h3 hw 0
    refine ⟨?_, ?_, ?_⟩
    · show angleAt (fanTile 3 o0 o1 w0 w1 h3 hw 0) 0 = _
      rw [a0.2.1]; push_cast; ring
    · show angleAt (fanTile 3 o0 o1 w0 w1 h3 hw 0) 1 = _
      rw [a0.2.2]; push_cast; ring
    · show angleAt (fanTile 3 o0 o1 w0 w1 h3 hw 0) 2 = _
      rw [a0.1]; unfold dd; push_cast; ring

end Erdos634.Draft.Wk43

#print axioms Erdos634.Draft.Wk43.cellDiss_data
