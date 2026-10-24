-- Draft/LaczFormalCombi1.lean -- the CONSTRUCTIVE half of Laczkovich, DCG 48 (2012), Theorem 3.6 / Corollary 3.7:
-- a right triangle with legs a, b tiles every rectangle [0, m a] x [0, n b] (m, n >= 1) with 2 m n congruent copies
-- (so the rectangle has side ratio (m/n)(a/b), a rational multiple of the ratio of the perpendicular sides of the tile),
-- and, in particular, the square when a/b is rational.  Real `RTiling`s (axis-aligned grid, via `S2AllTheta.gridT`).
-- NOT proved here: the 'only if' half (Thm 3.6: a rectangle tiled by congruent triangles forces a right triangle, ratio a
-- rational multiple), which cites Combinatorica 10 (1990) Thm 2 and Thm 23 (not in the work item).
-- NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Comput. Geom. 48 (2012) Thm 3.6, Cor 3.7; Combinatorica 10 (1990)), Beeson, Beeson-Zhang.
import Erdos634.Draft.S2AllTheta
import Erdos634.RegionDissection

open scoped Classical
open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.RegionTiling Erdos634.RegionDissection
open Erdos634.Draft.CollarParam (Rect)
open Erdos634.Draft.WBrickF (LT UT hull_LT hull_UT LT_union_UT)

namespace Erdos634.Laczkovich.Combi1

/-- the axis-parallel scaling `(x, y) |-> (a x, b y)` as a linear map into the plane. -/
noncomputable def ThL (a b : ℝ) : (ℝ × ℝ) →ₗ[ℝ] Plane where
  toFun z := mkPt (a * z.1) (b * z.2)
  map_add' x y := by
    ext i; fin_cases i <;> simp [mul_add]
  map_smul' c x := by
    ext i; fin_cases i <;> simp <;> ring

theorem ThL_apply (a b : ℝ) (z : ℝ × ℝ) : ThL a b z = mkPt (a * z.1) (b * z.2) := rfl

/-- the same as an additive homeomorphism `R^2 -> Plane`. -/
noncomputable def Th0 {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) : (ℝ × ℝ) ≃ₜ Plane where
  toFun := ThL a b
  invFun q := (q 0 / a, q 1 / b)
  left_inv z := by
    ext <;> simp [ThL_apply] <;> field_simp
  right_inv q := by
    ext i; fin_cases i <;> simp [ThL_apply] <;> field_simp
  continuous_toFun := LinearMap.continuous_of_finiteDimensional _
  continuous_invFun := by
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_apply 0 |>.comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ))).div_const _
    · exact (continuous_apply 1 |>.comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ))).div_const _

theorem Th0_apply {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (z : ℝ × ℝ) : Th0 ha hb z = mkPt (a * z.1) (b * z.2) := rfl

theorem Th0_add {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (x y : ℝ × ℝ) : Th0 ha hb (x + y) = Th0 ha hb x + Th0 ha hb y :=
  (ThL a b).map_add x y


theorem dist_pts_eq (x₁ y₁ x₂ y₂ x₁' y₁' x₂' y₂' : ℝ)
    (h : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 = (x₁' - x₂') ^ 2 + (y₁' - y₂') ^ 2) :
    dist (mkPt x₁ y₁) (mkPt x₂ y₂) = dist (mkPt x₁' y₁') (mkPt x₂' y₂') := by
  have h2 : dist (mkPt x₁ y₁) (mkPt x₂ y₂) ^ 2 = dist (mkPt x₁' y₁') (mkPt x₂' y₂') ^ 2 := by
    rw [dist_sq_mkPt, dist_sq_mkPt]; exact h
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp h2

theorem disj_LU1' : Disjoint (interior (LT 1 1)) (interior (UT 1 1)) := Erdos634.Draft.S2AllTheta.disj_LU1

section cell
variable {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
include ha hb

theorem detA (u v w : ℝ × ℝ) (h : (v.1 - u.1) * (w.2 - u.2) - (w.1 - u.1) * (v.2 - u.2) ≠ 0) :
    det3 (a * u.1) (b * u.2) (a * v.1) (b * v.2) (a * w.1) (b * w.2) ≠ 0 := by
  intro h'
  apply h
  simp only [det3] at h'
  have : a * b * ((v.1 - u.1) * (w.2 - u.2) - (w.1 - u.1) * (v.2 - u.2)) = 0 := by linarith
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd h0 (mul_pos ha hb).ne'
  · exact h0

/-- the triangle with vertices `Th0 u, Th0 v, Th0 w` (scaled unit-square coordinates). -/
noncomputable def triS (u v w : ℝ × ℝ) (h : (v.1 - u.1) * (w.2 - u.2) - (w.1 - u.1) * (v.2 - u.2) ≠ 0) : Tri :=
  mkTri (a * u.1) (b * u.2) (a * v.1) (b * v.2) (a * w.1) (b * w.2) (detA ha hb u v w h)

theorem carrier_triS (u v w : ℝ × ℝ) (h) :
    (triS ha hb u v w h).carrier = ThL a b '' convexHull ℝ {u, v, w} := by
  have hr : Set.range (triS ha hb u v w h).pts = ThL a b '' {u, v, w} := by
    ext x
    simp only [Set.mem_range, Set.image_insert_eq, Set.image_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, triS, mkTri_pts]
    constructor
    · rintro ⟨k, rfl⟩; fin_cases k <;> simp [ThL_apply]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by simp [ThL_apply]⟩
      · exact ⟨1, by simp [ThL_apply]⟩
      · exact ⟨2, by simp [ThL_apply]⟩
  rw [Tri.carrier, hr]
  exact ((ThL a b).image_convexHull ({u, v, w} : Set (ℝ × ℝ))).symm

/-- lower half of the cell `[0,a] x [0,b]`: right angle at `(a, 0)`, legs `a` and `b`. -/
noncomputable def cellL : Tri := triS ha hb (0, 0) (1, 0) (1, 1) (by norm_num)
/-- upper half: the half-turn image of the lower half. -/
noncomputable def cellU : Tri := triS ha hb (1, 1) (0, 1) (0, 0) (by norm_num)

theorem carrier_cellL : (cellL ha hb).carrier = ThL a b '' LT 1 1 := by
  rw [cellL, carrier_triS, hull_LT 1 1 one_pos one_pos]

theorem carrier_cellU : (cellU ha hb).carrier = ThL a b '' UT 1 1 := by
  rw [cellU, carrier_triS, ← hull_UT 1 1 one_pos one_pos]
  congr 2
  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

/-- the two halves are congruent (SSS: sides `a`, `b`, `sqrt (a^2+b^2)`). -/
theorem cellU_congr : (cellU ha hb).Congruent (cellL ha hb) := by
  refine Erdos634.SssCongruent.congruent_of_dist_three ?_ ?_ ?_ <;>
    simp only [cellU, cellL, triS, mkTri_pts] <;> refine dist_pts_eq _ _ _ _ _ _ _ _ ?_ <;>
    simp <;> ring

/-- the cell is tiled by its two halves. -/
noncomputable def cellRT : RTiling (Th0 ha.ne' hb.ne' '' Rect 0 1 0 1) (cellL ha hb) 2 where
  tile := ![cellL ha hb, cellU ha hb]
  covers := by
    rw [← LT_union_UT 1 1 one_pos one_pos, Set.image_union]
    ext x
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · left; simpa [carrier_cellL] using hi
      · right; simpa [carrier_cellU] using hi
    · rintro (h | h)
      · exact ⟨0, by simpa [carrier_cellL] using h⟩
      · exact ⟨1, by simpa [carrier_cellU] using h⟩
  disj := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simpa [carrier_cellL, carrier_cellU] using Erdos634.Draft.S2AllTheta.disjT (Th0 ha.ne' hb.ne') disj_LU1'
    · simpa [carrier_cellL, carrier_cellU] using (Erdos634.Draft.S2AllTheta.disjT (Th0 ha.ne' hb.ne') disj_LU1').symm
    · exact absurd rfl hij
  cong := by
    intro i; fin_cases i
    · exact Tri.Congruent.refl _
    · exact cellU_congr ha hb

end cell


/-- the axis-parallel rectangle `[0, W] x [0, H]` in the plane. -/
def RectP (W H : ℝ) : Set Plane := {p | 0 ≤ p 0 ∧ p 0 ≤ W ∧ 0 ≤ p 1 ∧ p 1 ≤ H}

theorem image_rect {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (W H : ℝ) :
    Th0 ha.ne' hb.ne' '' Rect 0 W 0 H = RectP (a * W) (b * H) := by
  ext p
  simp only [Set.mem_image, Rect, RectP, Set.mem_setOf_eq]
  constructor
  · rintro ⟨z, ⟨h1, h2, h3, h4⟩, rfl⟩
    simp only [Th0_apply, mkPt_zero, mkPt_one]
    refine ⟨by positivity, by nlinarith, by positivity, by nlinarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨(p 0 / a, p 1 / b), ⟨by positivity, ?_, by positivity, ?_⟩, ?_⟩
    · show p 0 / a ≤ W; rw [div_le_iff₀ ha]; linarith
    · show p 1 / b ≤ H; rw [div_le_iff₀ hb]; linarith
    · ext i; fin_cases i <;> simp [Th0_apply] <;> field_simp

/-- **A right triangle with legs `a`, `b` tiles the rectangle `[0, m a] x [0, n b]` with `2 m n` congruent copies.** -/
noncomputable def rectRT {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k l : ℕ) :
    RTiling (RectP (((k + 1 : ℕ) : ℝ) * a) (((l + 1 : ℕ) : ℝ) * b)) (cellL ha hb) (2 * (k + 1 : ℕ) * (l + 1 : ℕ)) := by
  have g := Erdos634.Draft.S2AllTheta.gridT (Th0 ha.ne' hb.ne') (Th0_add ha.ne' hb.ne') one_pos one_pos
    (cellRT ha hb) k l
  refine Erdos634.Draft.CollarParam.RTiling.castN (by push_cast; ring)
    (Erdos634.Draft.CollarParam.RTiling.cast ?_ g)
  rw [image_rect ha hb]
  congr 1 <;> push_cast <;> ring

/-- The model tile has legs `a`, `b` and a right angle (vertex 1). -/
theorem cellL_legs {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    dist ((cellL ha hb).pts 0) ((cellL ha hb).pts 1) = a ∧ dist ((cellL ha hb).pts 1) ((cellL ha hb).pts 2) = b ∧
    cornerAngle ((cellL ha hb).pts 2) ((cellL ha hb).pts 1) ((cellL ha hb).pts 0) = Real.pi / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · show dist (mkPt (a * 0) (b * 0)) (mkPt (a * 1) (b * 0)) = a
    rw [EuclideanSpace.dist_eq]; simp [Fin.sum_univ_two, mkPt]; exact Real.sqrt_sq ha.le
  · show dist (mkPt (a * 1) (b * 0)) (mkPt (a * 1) (b * 1)) = b
    rw [EuclideanSpace.dist_eq]; simp [Fin.sum_univ_two, mkPt]; exact Real.sqrt_sq hb.le
  · show EuclideanGeometry.angle (mkPt (a * 1) (b * 1)) (mkPt (a * 1) (b * 0)) (mkPt (a * 0) (b * 0)) = Real.pi / 2
    unfold EuclideanGeometry.angle
    rw [← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    simp [PiLp.inner_apply, Fin.sum_univ_two, mkPt]

/-- **Laczkovich, DCG 48 (2012), Thm 3.6 (constructive half) as a real dissection.**  For a right triangle of legs `a`, `b`
(`cellL`) and positive integers `m`, `n`, the rectangle `[0, m a] x [0, n b]` (side ratio `(m/n) (a/b)`) is dissected into
`2 m n` triangles congruent to it. -/
theorem thm36_if {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    ∃ D : CongruentRegionDissection (2 * m * n), D.region = RectP (m * a) (n * b) ∧ D.model = cellL ha hb := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let R := rectRT ha hb k l
  exact ⟨⟨⟨_, R.tile, R.covers, R.disj⟩, cellL ha hb, R.cong⟩, rfl, rfl⟩

/-- **Cor 3.7, 'if' direction:** if the legs have rational ratio `a/b = q/p` (`p`, `q` positive integers) the square of side
`p a = q b` is tiled by `2 p q` congruent right triangles. -/
theorem cor37_if {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (hab : (p : ℝ) * a = q * b) :
    ∃ D : CongruentRegionDissection (2 * p * q), D.region = RectP (p * a) (p * a) ∧ D.model = cellL ha hb := by
  obtain ⟨D, h1, h2⟩ := thm36_if ha hb p q hp hq
  exact ⟨D, by rw [h1, hab], h2⟩

/-- WITNESS: the 3-4-5 right triangle (legs 3, 4) tiles the 2 x 3 block, a 6 x 12 rectangle, with 12 tiles. -/
theorem thm36_if_witness :
    ∃ D : CongruentRegionDissection (2 * 2 * 3), D.region = RectP (2 * 3) (3 * 4) :=
  let ⟨D, h, _⟩ := thm36_if (a := 3) (b := 4) (by norm_num) (by norm_num) 2 3 (by norm_num) (by norm_num)
  ⟨D, by simpa using h⟩

/-- WITNESS of the square: legs 2 and 3, `3 * 2 = 2 * 3`, the square of side 6 with 12 tiles. -/
theorem cor37_if_witness :
    ∃ D : CongruentRegionDissection (2 * 3 * 2), D.region = RectP (3 * 2) (3 * 2) :=
  let ⟨D, h, _⟩ := cor37_if (a := 2) (b := 3) (by norm_num) (by norm_num) 3 2 (by norm_num) (by norm_num) (by norm_num)
  ⟨D, by simpa using h⟩

end Erdos634.Laczkovich.Combi1

#print axioms Erdos634.Laczkovich.Combi1.thm36_if
#print axioms Erdos634.Laczkovich.Combi1.cor37_if
#print axioms Erdos634.Laczkovich.Combi1.cellL_legs
#print axioms Erdos634.Laczkovich.Combi1.thm36_if_witness
#print axioms Erdos634.Laczkovich.Combi1.cor37_if_witness
