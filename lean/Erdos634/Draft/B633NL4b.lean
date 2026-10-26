import Mathlib
import Erdos634.Draft.B633NL4a
import Erdos634.Draft.RefineTiles
import Erdos634.Draft.LaczFormal9j
import Erdos634.Draft.LaczFormalDM140T53e
import Erdos634.Draft.B633NI

/-!
# B633NL4b: a REAL non-reptile tiling with SQUARE `N` of an ISOSCELES triangle: witness for the hypotheses of Theorem 3 of Beeson-Laczkovich-Zhang

NOTE, UNAUDITED.  Credit: Beeson-Laczkovich-Zhang (Thm 3), Snover-Waiveris-Williams (the `a^2 + b^2` dissection of the right triangle with legs `1 : 7`, `B633NL4a`), Laczkovich (the altitude split of an isosceles triangle, `Laczkovich9.isosceles_split`),
Beeson-Rosu, Bonfioli, Paliy, Herdt.  Formalization debt, not progress on the /goal outcomes.

The earlier report found no explicit non-reptile square-`N` tiling in the corpus.  Here: `S` = the isosceles triangle `(0,0), (2,14), (50,0)` (apex `(50,0)`), the union of two copies of the right triangle `H` with legs `1 : 7`
(`H = (0,0), (1,7), (50,0)`).  `S` is cut by its altitude into 2 copies of `H`; `H` is cut by `sww_explicit 1 7` into `1 + 49 = 50` congruent copies of a small right triangle; composing (a copy of `RefineTiles.refine_congruent`
with the target exposed) gives a `CongruentDissection (2 * 50)` of `S`, `N = 100 = 10^2`.  The tile has angles `(arctan 1/7, ..)` with all three angles distinct, so the target (base angles equal) is NOT similar to the tile: not a reptiling.
So the hypotheses of `B633NI.thm3` (non-reptile, `N` square) are satisfiable, with the first alternative of its conclusion (`T` isosceles) holding.
-/

open Real Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.TheoremPConditional Erdos634.DissectionMap Erdos634.Draft.RefineTiles
open Erdos634.Laczkovich9 (halfTri0 isosceles_split h0_pts0 h0_pts1 h0_pts2 iso_sides_iff_angles)

namespace Erdos634.Draft.B633NL4b

theorem refine_t {N M : ℕ} (D : CongruentDissection N) (E : CongruentDissection M)
    (hE : D.model.Congruent E.target) :
    ∃ F : CongruentDissection (N * M), F.target = D.target ∧ F.model = E.model := by
  classical
  have hex : ∀ i : Fin N, ∃ (h : Plane ≃ᵢ Plane) (σ : Equiv.Perm (Fin 3)),
      ∀ k, h ((D.tile i).pts k) = E.target.pts (σ k) := fun i =>
    ((D.tiles_congruent i).trans hE)
  choose h σ hh using hex
  let inner : Fin N → Dissection M := fun i => mapDissection (isoAff (h i).symm) E.toDissection
  have hpts : ∀ i k, isoAff (h i).symm (E.target.pts (σ i k)) = (D.tile i).pts k := by
    intro i k
    rw [isoAff_apply, ← hh i k]; exact (h i).symm_apply_apply _
  have hin : ∀ i, ((inner i).target).carrier = (D.tile i).carrier := by
    intro i
    show (mapTri (isoAff (h i).symm) E.target).carrier = _
    simp only [mapTri, Tri.carrier]
    congr 1
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      obtain ⟨k, rfl⟩ := (σ i).surjective j
      exact ⟨k, (hpts i k).symm⟩
    · rintro ⟨k, rfl⟩
      exact ⟨σ i k, hpts i k⟩
  refine ⟨{ toDissection := Erdos634.Compose.compose D.toDissection inner hin
            model := E.model
            tiles_congruent := fun n => ?_ }, rfl, rfl⟩
  rw [Erdos634.Compose.compose_tile]
  refine Tri.Congruent.trans (U := E.tile (finProdFinEquiv.symm n).2) ?_ (E.tiles_congruent _)
  exact ⟨h (finProdFinEquiv.symm n).1, 1, fun k => by simp [inner, mapTri, mapDissection, isoAff_apply]⟩


noncomputable def S100 : Erdos634.Geometry.Tri := Erdos634.CertCoord.mkTri 0 0 2 14 50 0 (by unfold Erdos634.CertCoord.det3; norm_num)

theorem S100_pts : S100.pts = ![mkPt 0 0, mkPt 2 14, mkPt 50 0] := rfl

theorem S100_iso : dist (S100.pts 2) (S100.pts 0) = dist (S100.pts 2) (S100.pts 1) := by
  show dist (mkPt 50 0) (mkPt 0 0) = dist (mkPt 50 0) (mkPt 2 14)
  rw [Erdos634.Draft.SumTwoSquares.dsq 50 0 0 0 50 (by norm_num) (by norm_num),
    Erdos634.Draft.SumTwoSquares.dsq 50 0 2 14 50 (by norm_num) (by norm_num)]

theorem S100_mid : Erdos634.Draft.LaczFormal.Mid S100 = mkPt 1 7 := by
  rw [← Erdos634.Laczkovich9.mid_coords]
  have a : S100.pts 0 0 = 0 := by show (mkPt 0 0) 0 = 0; simp [mkPt_zero]
  have b : S100.pts 1 0 = 2 := by show (mkPt 2 14) 0 = 2; simp [mkPt_zero]
  have c : S100.pts 0 1 = 0 := by show (mkPt 0 0) 1 = 0; simp [mkPt_one]
  have d : S100.pts 1 1 = 14 := by show (mkPt 2 14) 1 = 14; simp [mkPt_one]
  rw [a, b, c, d]; norm_num

/-- **Witness for the hypotheses of Thm 3 (Beeson-Laczkovich-Zhang)**: a real `CongruentDissection` with `N = 100 = 10^2`, isosceles target, NOT a reptiling. -/
theorem thm3_witness : ∃ (N : ℕ) (D : CongruentDissection N), IsSquare N ∧
    (∃ i j : Fin 3, i ≠ j ∧ D.target.angleAt i = D.target.angleAt j) ∧
    ¬ [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2].Perm
      [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] := by
  obtain ⟨D2, hD2t, hD2m⟩ := isosceles_split S100 S100_iso
  obtain ⟨E, -, -, hEt, hEm⟩ := Erdos634.Draft.B633NL4a.sww_explicit 1 7 (by norm_num) (by norm_num)
  have hE0 : E.target.pts 0 = mkPt 1 7 := by have := hEt 0; simpa using this
  have hE1 : E.target.pts 1 = mkPt 0 0 := by have := hEt 1; simpa using this
  have hE2 : E.target.pts 2 = mkPt 50 0 := by
    have := hEt 2; simp at this; rw [this]; norm_num
  have hcong : D2.model.Congruent E.target := by
    rw [hD2m]
    refine ⟨IsometryEquiv.refl Plane, Equiv.swap 0 1, fun k => ?_⟩
    fin_cases k
    · show (halfTri0 S100).pts 0 = E.target.pts (Equiv.swap (0 : Fin 3) 1 0)
      rw [show Equiv.swap (0 : Fin 3) 1 0 = 1 by decide, hE1, h0_pts0]; rfl
    · show (halfTri0 S100).pts 1 = E.target.pts (Equiv.swap (0 : Fin 3) 1 1)
      rw [show Equiv.swap (0 : Fin 3) 1 1 = 0 by decide, hE0, h0_pts1, S100_mid]
    · show (halfTri0 S100).pts 2 = E.target.pts (Equiv.swap (0 : Fin 3) 1 2)
      rw [show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide, hE2, h0_pts2]; rfl
  obtain ⟨F, hFt, hFm⟩ := refine_t D2 E hcong
  have hFt' : F.target = S100 := hFt.trans hD2t
  have hiso := (iso_sides_iff_angles S100 2).mp S100_iso
  have e1 : (2 : Fin 3) + 1 = 0 := by decide
  have e2 : (2 : Fin 3) + 2 = 1 := by decide
  rw [e1, e2] at hiso
  refine ⟨2 * (1 * 1 + 7 * 7), F, ⟨10, by norm_num⟩, ⟨0, 1, by decide, by rw [hFt']; exact hiso⟩, ?_⟩
  -- the tile angles are pairwise distinct
  have hpts : ∀ k, E.model.pts k = (![mkPt 0 7, mkPt 1 0, mkPt 0 0] : Fin 3 → Plane) k := by
    intro k; have := hEm k; simpa using this
  have d01 : dist (E.model.pts 1) (E.model.pts 2) = 1 := by
    rw [hpts 1, hpts 2]; exact Erdos634.Draft.SumTwoSquares.dsq 1 0 0 0 1 (by norm_num) (by norm_num)
  have d20 : dist (E.model.pts 2) (E.model.pts 0) = 7 := by
    rw [hpts 2, hpts 0]; exact Erdos634.Draft.SumTwoSquares.dsq 0 0 0 7 7 (by norm_num) (by norm_num)
  have d01' : 7 < dist (E.model.pts 0) (E.model.pts 1) := by
    rw [hpts 0, hpts 1]
    show 7 < dist (mkPt (0 : ℝ) 7) (mkPt 1 0)
    have h := dist_sq_mkPt 0 7 1 0
    nlinarith [dist_nonneg (x := mkPt (0 : ℝ) 7) (y := mkPt 1 0)]
  have l01 : E.model.angleAt 0 < E.model.angleAt 1 :=
    Erdos634.TilePlacement.angleAt_lt E.model 0 (by show dist (E.model.pts 1) (E.model.pts 2) < dist (E.model.pts 2) (E.model.pts 0); rw [d01, d20]; norm_num)
  have l12 : E.model.angleAt 1 < E.model.angleAt 2 :=
    Erdos634.TilePlacement.angleAt_lt E.model 1 (by show dist (E.model.pts 2) (E.model.pts 0) < dist (E.model.pts 0) (E.model.pts 1); rw [d20]; exact d01')
  intro hP
  rw [hFt', hFm] at hP
  have hnd : [E.model.angleAt 0, E.model.angleAt 1, E.model.angleAt 2].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true]
    exact ⟨⟨ne_of_lt l01, ne_of_lt (by linarith)⟩, ne_of_lt l12⟩
  have hnd' := hP.nodup_iff.2 hnd
  simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at hnd'
  exact hnd'.1.1 (by simpa [Fin.isValue] using hiso)

end Erdos634.Draft.B633NL4b

#print axioms Erdos634.Draft.B633NL4b.thm3_witness
