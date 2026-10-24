import Mathlib
import Erdos634.Draft.BeesonMap30a
import Erdos634.CevianTiling28Bridge
import Erdos634.CellCoord
import Erdos634.SssCongruent

/-!
# Beeson map, batch 30b: WITNESS for the gluing lemma -- the 44-tiling of the isosceles-beta triangle (printed Lemma 40, Figure 10) built by gluing

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229v4, Lemma 40 and the 44-tiling), Beeson-Rosu (2607.23453v2, Lemma 40 "trisector
decomposition" and Figure 10: "quadratic tiling of 16 tiles and a triquadratic tiling of 28"), Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

Instance `(m,k,j) = (1,2,2)`, tile `(a,b,c) = (2,3,4)` scaled by 8 (coordinates of `CevianTiling28`):
`E = (0,0)`, `C = (112,0)`, `B = (24, 24 sqrt 15)` is the target of the certified 28-tiling (`CevianTiling28Bridge.dissection`, triquadratic shape
`(2 alpha, beta, alpha+beta)`); `A = (-64, 0)`; `ABE` is similar to the tile with ratio `jk = 4` (`|AE| = 64`, `|BE| = 96`, `|AB| = 128`), tiled
by `Subdivision.ladderDissection` into `4*4 = 16` cells (the quadratic tiling); `ABC` is isosceles with `|AB| = |BC| = 128`, `|AC| = 176`
(`16 : 16 : 22`).  `glued44` is a `CongruentDissection 44` of `ABC` obtained from `BeesonMap30a.glue_cevian` -- every hypothesis of the gluing
lemma is exhibited, so the lemma is not vacuous.
-/

open scoped Classical

namespace Erdos634.Draft.BeesonMap30b

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Subdivision Erdos634.SssCongruent
open Erdos634.Draft.BeesonMap30a

noncomputable section

local notation "s15" => Real.sqrt 15

theorem hs2 : (s15) ^ 2 = 15 := Real.sq_sqrt (by norm_num)
theorem hs0 : 0 < s15 := Real.sqrt_pos.mpr (by norm_num)

theorem carrier_eq3 (T : Tri) :
    T.carrier = convexHull ℝ ({T.pts 0, T.pts 1, T.pts 2} : Set Plane) := by
  unfold Tri.carrier
  congr 1
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · intro hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

/-- The 28-tiling's target in plain coordinates: `E = (0,0)`, `C = (112,0)`, `B = (24, 24 sqrt 15)`. -/
theorem target28_pts :
    CevianTiling28Bridge.targetTri.pts 0 = mkPt 0 0 ∧ CevianTiling28Bridge.targetTri.pts 1 = mkPt 112 0 ∧
      CevianTiling28Bridge.targetTri.pts 2 = mkPt 24 (24 * s15) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp [CevianTiling28Bridge.targetTri, CevianTiling28Bridge.target, mkTri, CevianTiling28.t1, CevianTiling28.t2,
      CevianTiling28.t3, CevianTiling28.q1, CevianTiling28.q2, CevianTiling28.q3, Erdos634.Z15Real.toR,
      Erdos634.Z15Real.zx, Erdos634.Z15Real.zy, CevianTiling28Bridge.toZPt]

def Ap : Plane := mkPt (-64) 0
def Bp : Plane := mkPt 24 (24 * s15)
def Cp : Plane := mkPt 112 0
def Ep : Plane := mkPt 0 0

theorem det_ABC : det3 (-64) 0 24 (24 * s15) 112 0 ≠ 0 := by
  unfold det3
  have := hs0
  intro h
  nlinarith

theorem det_T0 : det3 (-64) 0 (-48) 0 (-42) (6 * s15) ≠ 0 := by
  unfold det3
  have := hs0
  intro h
  nlinarith

/-- The big triangle `ABC` (isosceles, sides `128, 128, 176`). -/
def triABC : Tri := mkTri (-64) 0 24 (24 * s15) 112 0 det_ABC

/-- The tile triangle of side ratio `1/4` of `ABE`: `X = A`, `Y = A + (E-A)/4`, `Z = A + (B-A)/4`. -/
def tile0 : Tri := mkTri (-64) 0 (-48) 0 (-42) (6 * s15) det_T0

theorem mkPt_sub_add (x y u v : ℝ) : mkPt x y - mkPt u v = mkPt (x - u) (y - v) := by
  ext i; fin_cases i <;> simp [mkPt]

theorem big_pts :
    (bigTri (mkPt (-64) 0) (mkPt (-48) 0) (mkPt (-42) (6 * s15)) tile0.indep 4 (by norm_num)).pts 1 = Ep ∧
    (bigTri (mkPt (-64) 0) (mkPt (-48) 0) (mkPt (-42) (6 * s15)) tile0.indep 4 (by norm_num)).pts 2 = Bp := by
  constructor
  · show P _ _ _ 4 0 = _
    unfold P Ep
    ext i; fin_cases i <;> simp [mkPt] <;> norm_num
  · show P _ _ _ 0 4 = _
    unfold P Bp
    ext i; fin_cases i <;> simp [mkPt] <;> ring

theorem tile0_sq01 : dist (tile0.pts 0) (tile0.pts 1) ^ 2 = 256 := by
  show dist (mkPt (-64) 0) (mkPt (-48) 0) ^ 2 = 256
  rw [dist_sq_mkPt]; norm_num

theorem tile0_sq12 : dist (tile0.pts 1) (tile0.pts 2) ^ 2 = 576 := by
  show dist (mkPt (-48) 0) (mkPt (-42) (6 * s15)) ^ 2 = 576
  rw [dist_sq_mkPt]; linear_combination 36 * hs2

theorem tile0_sq20 : dist (tile0.pts 2) (tile0.pts 0) ^ 2 = 1024 := by
  show dist (mkPt (-42) (6 * s15)) (mkPt (-64) 0) ^ 2 = 1024
  rw [dist_sq_mkPt]; linear_combination 36 * hs2

/-- The exact squared sides of the 28-tiling's model tile. -/
theorem model28_sq :
    dist (CevianTiling28Bridge.dissection.model.pts 0) (CevianTiling28Bridge.dissection.model.pts 1) ^ 2 = 1024 ∧
    dist (CevianTiling28Bridge.dissection.model.pts 1) (CevianTiling28Bridge.dissection.model.pts 2) ^ 2 = 256 ∧
    dist (CevianTiling28Bridge.dissection.model.pts 2) (CevianTiling28Bridge.dissection.model.pts 0) ^ 2 = 576 := by
  open Erdos634.Z15Real CevianTiling28Bridge in
  have e01 : CevianTiling28.dist2 (vertexOf CevianTiling28.tiles.headI 0) (vertexOf CevianTiling28.tiles.headI 1)
      = ((1024 : ℤ), (0 : ℤ)) := by decide
  have e12 : CevianTiling28.dist2 (vertexOf CevianTiling28.tiles.headI 1) (vertexOf CevianTiling28.tiles.headI 2)
      = ((256 : ℤ), (0 : ℤ)) := by decide
  have e20 : CevianTiling28.dist2 (vertexOf CevianTiling28.tiles.headI 2) (vertexOf CevianTiling28.tiles.headI 0)
      = ((576 : ℤ), (0 : ℤ)) := by decide
  rw [show CevianTiling28Bridge.dissection.model
      = CevianTiling28Bridge.pieceTri CevianTiling28Bridge.headI_mem_tiles from rfl]
  refine ⟨?_, ?_, ?_⟩
  · show dist ((CevianTiling28Bridge.pieceTri CevianTiling28Bridge.headI_mem_tiles).pts 0) _ ^ 2 = _
    rw [CevianTiling28Bridge.pieceTri_dist_sq _ CevianTiling28Bridge.headI_mem_tiles 0 1, e01]
    simp [Erdos634.Z15Real.toR]
  · show dist ((CevianTiling28Bridge.pieceTri CevianTiling28Bridge.headI_mem_tiles).pts 1) _ ^ 2 = _
    rw [CevianTiling28Bridge.pieceTri_dist_sq _ CevianTiling28Bridge.headI_mem_tiles 1 2, e12]
    simp [Erdos634.Z15Real.toR]
  · show dist ((CevianTiling28Bridge.pieceTri CevianTiling28Bridge.headI_mem_tiles).pts 2) _ ^ 2 = _
    rw [CevianTiling28Bridge.pieceTri_dist_sq _ CevianTiling28Bridge.headI_mem_tiles 2 0, e20]
    simp [Erdos634.Z15Real.toR]

/-- The quadratic tile `tile0` is congruent to the 28-tiling's model tile. -/
theorem tile0_congruent : tile0.Congruent CevianTiling28Bridge.dissection.model := by
  obtain ⟨m01, m12, m20⟩ := model28_sq
  refine congruent_of_sq_dist_perm (finRotate 3) ?_
  have r0 : finRotate 3 0 = 1 := by decide
  have r1 : finRotate 3 1 = 2 := by decide
  have r2 : finRotate 3 2 = 0 := by decide
  have c01 := tile0_sq01
  have c12 := tile0_sq12
  have c20 := tile0_sq20
  have m10 : dist (CevianTiling28Bridge.dissection.model.pts 1) (CevianTiling28Bridge.dissection.model.pts 0) ^ 2 = 1024 := by
    rw [dist_comm]; exact m01
  have m21 : dist (CevianTiling28Bridge.dissection.model.pts 2) (CevianTiling28Bridge.dissection.model.pts 1) ^ 2 = 256 := by
    rw [dist_comm]; exact m12
  have m02 : dist (CevianTiling28Bridge.dissection.model.pts 0) (CevianTiling28Bridge.dissection.model.pts 2) ^ 2 = 576 := by
    rw [dist_comm]; exact m20
  have c10 : dist (tile0.pts 1) (tile0.pts 0) ^ 2 = 256 := by rw [dist_comm]; exact c01
  have c21 : dist (tile0.pts 2) (tile0.pts 1) ^ 2 = 576 := by rw [dist_comm]; exact c12
  have c02 : dist (tile0.pts 0) (tile0.pts 2) ^ 2 = 1024 := by rw [dist_comm]; exact c20
  intro i j
  fin_cases i <;> fin_cases j <;> simp [r0, r1, r2, c01, c12, c20, m01, m12, m20, c10, c21, c02, m10, m21, m02]

/-- **The quadratic tiling of `ABE`**: `Subdivision.ladderDissection` of the scale-4 triangle, `4*4 = 16` cells, all congruent to the 28-tiling's model. -/
def Q16 : CongruentDissection (4 * 4) where
  toDissection := ladderDissection (mkPt (-64) 0) (mkPt (-48) 0) (mkPt (-42) (6 * s15)) tile0.indep 4 (by norm_num)
  model := CevianTiling28Bridge.dissection.model
  tiles_congruent := fun n =>
    (ladderDissection_congruent (mkPt (-64) 0) (mkPt (-48) 0) (mkPt (-42) (6 * s15)) tile0.indep 4
      (by norm_num) n).symm.trans tile0_congruent

/-- The cutting line `BE`. -/
def fcut : Plane →ᵃ[ℝ] ℝ := Erdos634.CertGeom.lineFun 0 0 24 (24 * s15)

theorem fcut_B : fcut Bp = 0 := by
  simp [fcut, Bp]

theorem fcut_E : fcut Ep = 0 := by
  simp [fcut, Ep]

theorem fcut_A : 0 ≤ fcut Ap := by
  have := hs0
  simp [fcut, Ap]

theorem fcut_lin : fcut.linear ≠ 0 :=
  Erdos634.CertGeom.lineFun_linear_ne_zero (Or.inl (by norm_num))

theorem hE_pt : Ep = (1 - (4 / 11 : ℝ)) • Ap + (4 / 11 : ℝ) • Cp := by
  ext i; fin_cases i <;> simp [Ep, Ap, Cp] <;> norm_num

theorem h1_c28 : CevianTiling28Bridge.dissection.target.carrier
    = convexHull ℝ ({Ep, Bp, Cp} : Set Plane) := by
  show CevianTiling28Bridge.targetTri.carrier = _
  obtain ⟨p0, p1, p2⟩ := target28_pts
  rw [carrier_eq3, p0, p1, p2]
  have : ({Ep, Bp, Cp} : Set Plane) = {mkPt 0 0, mkPt 24 (24 * s15), mkPt 112 0} := rfl
  rw [this, Set.pair_comm (mkPt 24 (24 * s15))]

theorem h2_q16 : Q16.target.carrier = convexHull ℝ ({Ap, Bp, Ep} : Set Plane) := by
  show (bigTri (mkPt (-64) 0) (mkPt (-48) 0) (mkPt (-42) (6 * s15)) tile0.indep 4 (by norm_num)).carrier = _
  obtain ⟨b1, b2⟩ := big_pts
  rw [carrier_eq3, b1, b2]
  have : ({Ap, Bp, Ep} : Set Plane) = {mkPt (-64) 0, Bp, Ep} := rfl
  rw [this, Set.pair_comm Bp Ep]
  rfl

theorem hT_abc : triABC.carrier = convexHull ℝ ({Ap, Bp, Cp} : Set Plane) := by
  rw [carrier_eq3]; rfl

/-- **Lemma 40, instance `(m,k,j) = (1,2,2)`**: the 28-tiling of the triquadratic triangle `EBC` and the 16-cell quadratic tiling of
`ABE`, glued by `glue_cevian`, give a `CongruentDissection (28 + 16)` of the isosceles triangle `ABC`. -/
theorem glued_aux : ∃ D : CongruentDissection (CevianTiling28.tiles.length + 4 * 4),
    D.target = triABC ∧ D.model = CevianTiling28Bridge.dissection.model :=
  glue_cevian CevianTiling28Bridge.dissection Q16 rfl (A := Ap) (B := Bp) (C := Cp) (E := Ep) (t := 4 / 11)
    (by norm_num) (by norm_num) hE_pt triABC hT_abc h1_c28 h2_q16 fcut fcut_lin fcut_B fcut_E fcut_A

theorem tiles28_length : CevianTiling28.tiles.length = 28 := by decide

/-- **The 44-tiling of the isosceles triangle `(16,16,22)` (scaled by 8) built by GLUING 28 + 16**, a witness of `glue_cevian`. -/
theorem glued44 : ∃ D : CongruentDissection 44,
    D.target = triABC ∧ D.model = CevianTiling28Bridge.dissection.model := by
  have h := glued_aux
  have hn : CevianTiling28.tiles.length + 4 * 4 = 44 := by rw [tiles28_length]
  rwa [hn] at h

end

end Erdos634.Draft.BeesonMap30b

#print axioms Erdos634.Draft.BeesonMap30b.glued44
#print axioms Erdos634.Draft.BeesonMap30a.glue_cevian
