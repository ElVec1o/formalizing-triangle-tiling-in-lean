import Mathlib
import Erdos634.Tiling44Bridge
import Erdos634.Draft.BRPFCInst

/-!
# BRPFX4: a REAL witness of the printed hypothesis of Lemma 34 (`BRPFCInst.L34Hyp`) at the apex `3 alpha` of the 44-tiling

NOTE, UNAUDITED.  Credit: Michael Beeson and Rosu (arXiv 2607.23453 v3, Lemma 34 and the proof of Theorem 37), Beeson (the 44-tiling data), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
Formalization debt, not progress on the /goal outcomes.

The 44-tiling `Tiling44Bridge.dissection` (isosceles target `8 (22, 16, 16)`, tile `8 (2, 3, 4)`, `m = 1`, `k = 2`, `j = 2`, apex `(88, 24 sqrt 15)`) has three tiles at its apex, `tiles[41]`, `tiles[42]`, `tiles[43]`.
The west tile `tiles[42]` lays its `c` edge (length 32) along the left leg and has its `b` edge (length 24, to `(82, 18 sqrt 15)`) from the apex; the middle tile `tiles[41]` has a vertex at the apex and its `c` edge (length 32,
to `(80, 16 sqrt 15)`) on the ray along that `b` edge.  With `e = 2 sqrt 2`, `f = 4 sqrt 2` (so `e f = 16 = a`, `f^2 - e^2 = 24 = b`, `f^2 = 32 = c`) this is exactly the printed hypothesis of Lemma 34 at `B` for the first tile
`tiles[42]`: `L34Hyp dissection e f apex (index 42)`.  `hba : f^2 - e^2 != e f` holds, so `nomirror_of_L34hyp` applies: no tile is a mirror image of `tiles[42]` beside its `b` edge.
-/

namespace Erdos634.Draft.BRPFX4

open Erdos634.Geometry Erdos634.Z15Real Erdos634.Tiling44Bridge Erdos634.CertCoord

/-- real point of a certificate point -/
noncomputable def pt (p : Tiling44.Pt) : Plane := mkPt (toR (zx (toZPt p))) (toR (zy (toZPt p)))

theorem len : Tiling44.tiles.length = 44 := by decide

theorem t42 : Tiling44.tiles[42]'(by decide) = ((66, 0, 0, 18), (82, 0, 0, 18), (88, 0, 0, 24)) := by decide
theorem t41 : Tiling44.tiles[41]'(by decide) = ((80, 0, 0, 16), (94, 0, 0, 18), (88, 0, 0, 24)) := by decide

theorem toR_int (n : ℤ) : toR (n, 0) = n := by simp [toR]

/-- the real vertices of tile `i` -/
theorem tile_pts (i : Fin Tiling44.tiles.length) (k : Fin 3) :
    (dissection.tile i).pts k = pt (vertexOf Tiling44.tiles[i.val] k) := by
  show (pieceTri (t := Tiling44.tiles[i.val]) (List.getElem_mem i.isLt)).pts k = _
  rw [pieceTri_pts]; rfl

theorem tile_dist_sq (i : Fin Tiling44.tiles.length) (k l : Fin 3) :
    dist ((dissection.tile i).pts k) ((dissection.tile i).pts l) ^ 2 =
      toR (Tiling44.dist2 (vertexOf Tiling44.tiles[i.val] k) (vertexOf Tiling44.tiles[i.val] l)) := by
  show dist ((pieceTri (t := Tiling44.tiles[i.val]) (List.getElem_mem i.isLt)).pts k)
    ((pieceTri (t := Tiling44.tiles[i.val]) (List.getElem_mem i.isLt)).pts l) ^ 2 = _
  exact pieceTri_dist_sq _ _ k l

theorem dist_eq_of_sq' {d s : ℝ} (hd : 0 ≤ d) (hs : 0 ≤ s) (h : d ^ 2 = s ^ 2) : d = s :=
  (pow_left_inj₀ hd hs two_ne_zero).mp h

/-- the indices of the two tiles -/
def i42 : Fin Tiling44.tiles.length := ⟨42, by decide⟩
def i41 : Fin Tiling44.tiles.length := ⟨41, by decide⟩

theorem i42_ne_i41 : i41 ≠ i42 := by decide

theorem v42 : vertexOf Tiling44.tiles[i42.val] 0 = (66, 0, 0, 18) ∧ vertexOf Tiling44.tiles[i42.val] 1 = (82, 0, 0, 18) ∧
    vertexOf Tiling44.tiles[i42.val] 2 = (88, 0, 0, 24) := by decide

theorem v41 : vertexOf Tiling44.tiles[i41.val] 0 = (80, 0, 0, 16) ∧ vertexOf Tiling44.tiles[i41.val] 1 = (94, 0, 0, 18) ∧
    vertexOf Tiling44.tiles[i41.val] 2 = (88, 0, 0, 24) := by decide

/-- squared edge lengths at the apex of tile 42: `c = 32` to vertex 0, `b = 24` to vertex 1 -/
theorem d42_02 : dist ((dissection.tile i42).pts 0) ((dissection.tile i42).pts 2) = 32 := by
  refine dist_eq_of_sq' dist_nonneg (by norm_num) ?_
  rw [tile_dist_sq]
  have : Tiling44.dist2 (vertexOf Tiling44.tiles[i42.val] 0) (vertexOf Tiling44.tiles[i42.val] 2) = (1024, 0) := by decide
  rw [this, toR_int]; norm_num

theorem d42_12 : dist ((dissection.tile i42).pts 1) ((dissection.tile i42).pts 2) = 24 := by
  refine dist_eq_of_sq' dist_nonneg (by norm_num) ?_
  rw [tile_dist_sq]
  have : Tiling44.dist2 (vertexOf Tiling44.tiles[i42.val] 1) (vertexOf Tiling44.tiles[i42.val] 2) = (576, 0) := by decide
  rw [this, toR_int]; norm_num

theorem d41_02 : dist ((dissection.tile i41).pts 0) ((dissection.tile i41).pts 2) = 32 := by
  refine dist_eq_of_sq' dist_nonneg (by norm_num) ?_
  rw [tile_dist_sq]
  have : Tiling44.dist2 (vertexOf Tiling44.tiles[i41.val] 0) (vertexOf Tiling44.tiles[i41.val] 2) = (1024, 0) := by decide
  rw [this, toR_int]; norm_num

/-- the apex is vertex 2 of both tiles -/
theorem apex42 : (dissection.tile i42).pts 2 = (dissection.tile i41).pts 2 := by
  rw [tile_pts, tile_pts, v42.2.2, v41.2.2]

/-- the `c` vertex of the middle tile lies on the ray from the apex through the `b` vertex of the west tile, at `4/3` of the way -/
theorem collinear : (dissection.tile i41).pts 0 =
    (dissection.tile i42).pts 2 + (4 / 3 : ℝ) • ((dissection.tile i42).pts 1 - (dissection.tile i42).pts 2) := by
  rw [tile_pts, tile_pts, tile_pts, v41.1, v42.2.1, v42.2.2]
  unfold pt
  ext i
  fin_cases i <;> simp [mkPt, toR, zx, zy, toZPt] <;> ring_nf <;> norm_num

noncomputable def eR : ℝ := 2 * Real.sqrt 2
noncomputable def fR : ℝ := 4 * Real.sqrt 2

theorem eR_fR : 0 < eR ∧ eR < fR ∧ fR ^ 2 - eR ^ 2 = 24 ∧ eR * fR = 16 ∧ fR ^ 2 = 32 := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  unfold eR fR
  refine ⟨by positivity, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- **The printed hypothesis of Lemma 34 at the apex of the 44-tiling, for the first tile `tiles[42]`.** -/
theorem l34hyp_44 : Erdos634.Draft.BRPFCInst.L34Hyp dissection eR fR ((dissection.tile i42).pts 2) i42 := by
  obtain ⟨he0, hef, hb, hef16, hf2⟩ := eR_fR
  intro E W hV hW
  obtain ⟨k, m, j, hkm, hkj, hmj, hk, hm, hj⟩ := hV
  have hinj := (dissection.tile i42).indep.injective
  have hk2 : k = 2 := hinj hk
  subst hk2
  rw [hb] at hW
  have hjm0 : ∀ m j : Fin 3, m ≠ j → (2 : Fin 3) ≠ m → (2 : Fin 3) ≠ j → (m = 0 ∧ j = 1) ∨ (m = 1 ∧ j = 0) := by decide
  rcases hjm0 m j hmj hkm hkj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨i41, i42_ne_i41, (dissection.tile i41).pts 0, (dissection.tile i41).pts 1, 4 / 3, by norm_num,
      ⟨2, 0, 1, by decide, by decide, by decide, apex42.symm, rfl, rfl⟩, ?_, Or.inr ?_⟩
    · rw [← hj]; exact collinear
    · rw [apex42, d41_02, hf2]
  · exfalso
    rw [← hj] at hW
    have := d42_02
    linarith

/-- the antecedent of the printed hypothesis is non-trivial: `tiles[42]` does have its `b` edge `W` from the apex -/
theorem l34hyp_44_nonvacuous : ∃ E W : Plane, Erdos634.Draft.SideRun.HasV dissection i42 ((dissection.tile i42).pts 2) E W ∧
    dist W ((dissection.tile i42).pts 2) = fR ^ 2 - eR ^ 2 := by
  obtain ⟨-, -, hb, -, -⟩ := eR_fR
  exact ⟨(dissection.tile i42).pts 0, (dissection.tile i42).pts 1, ⟨2, 0, 1, by decide, by decide, by decide, rfl, rfl, rfl⟩,
    by rw [hb, d42_12]⟩

/-- `nomirror_of_L34hyp` applied: no tile is a mirror image of `tiles[42]` beside its `b` edge at the apex -/
theorem nomirror_44 (T : Fin Tiling44.tiles.length) :
    ¬ Erdos634.Draft.SideRunGA.MirrorBeside dissection eR fR ((dissection.tile i42).pts 2) i42 T := by
  obtain ⟨he0, hef, hb, hef16, hf2⟩ := eR_fR
  exact Erdos634.Draft.BRPFCInst.nomirror_of_L34hyp dissection he0 hef (by rw [hb, hef16]; norm_num) _ i42 T l34hyp_44

end Erdos634.Draft.BRPFX4

#print axioms Erdos634.Draft.BRPFX4.l34hyp_44
#print axioms Erdos634.Draft.BRPFX4.nomirror_44
