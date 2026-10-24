-- Draft/LaczFormalDM140W1.lean -- Laczkovich (Discrete Math. 140 (1995)) Thm 5.4: a MULTI-PIECE, MULTI-SCALE, NON-EQUILATERAL-TILE witness for `thm54_similar`.
--   The side-6 equilateral triangle `EqT` (T51j4) is cut by the altitude from the apex into two (30,60,90) halves, and the right half is cut again by the altitude
--   from its right angle onto its hypotenuse.  Three tiles, all (30,60,90), hypotenuses 6, 3 sqrt 3, 3 (three different scales), model = the big half.
--   Every hypothesis of `T51i5.thm54_similar` holds (region = carrier of `EqT`, all angles pi/3); the conclusion is exhibited (the model has angle pi/3).
-- NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 5.4), Beeson-Zhang (SimRD, cevian gluing), Beeson-Rosu, Paliy.
import Erdos634.Draft.LaczFormalDM140T51j4
import Erdos634.Draft.BeesonMap30a

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.CertCoord Erdos634.CertGeom Erdos634.GlueCut
open Erdos634.Draft.SumTwoSquares Erdos634.Draft.LaczFormal.RG Erdos634.Draft.LaczFormal.T51j4

namespace Erdos634.Draft.LaczFormal.W1

theorem cos_core (T : Erdos634.Geometry.Tri) (k : Fin 3) (a b c : ℝ) (ha : T.oppLen k = a) (hb : T.oppLen (k + 1) = b)
    (hc : T.oppLen (k + 2) = c) (hb0 : 0 < b) (hc0 : 0 < c) :
    Real.cos (T.angleAt k) = (b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c) := by
  have := Erdos634.Draft.G3CAng.cos_angleAt_opp T k (by rw [hb]; exact hb0) (by rw [hc]; exact hc0)
  rw [ha, hb, hc] at this; exact this

theorem ang_pi6 (T : Erdos634.Geometry.Tri) (k : Fin 3) (L : ℝ) (hL : 0 < L) (h0 : T.oppLen k = L)
    (h : (T.oppLen (k + 1) = rt * L ∧ T.oppLen (k + 2) = 2 * L) ∨ (T.oppLen (k + 1) = 2 * L ∧ T.oppLen (k + 2) = rt * L)) :
    T.angleAt k = Real.pi / 6 := by
  have hr := rt_pos
  have hp : 0 < rt * L := mul_pos hr hL
  have hq : 0 < 2 * L := by linarith
  have hc : Real.cos (T.angleAt k) = rt / 2 := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [cos_core T k L _ _ h0 h1 h2 hp hq, div_eq_iff (by positivity)]
      linear_combination (-L ^ 2) * rt_sq
    · rw [cos_core T k L _ _ h0 h1 h2 hq hp, div_eq_iff (by positivity)]
      linear_combination (-L ^ 2) * rt_sq
  refine Real.injOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ ?_
  show Real.cos (T.angleAt k) = _
  rw [hc, Real.cos_pi_div_six]; rfl

theorem ang_pi3 (T : Erdos634.Geometry.Tri) (k : Fin 3) (L : ℝ) (hL : 0 < L) (h0 : T.oppLen k = rt * L)
    (h : (T.oppLen (k + 1) = L ∧ T.oppLen (k + 2) = 2 * L) ∨ (T.oppLen (k + 1) = 2 * L ∧ T.oppLen (k + 2) = L)) :
    T.angleAt k = Real.pi / 3 := by
  have hq : 0 < 2 * L := by linarith
  have hc : Real.cos (T.angleAt k) = 1 / 2 := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [cos_core T k _ _ _ h0 h1 h2 hL hq, div_eq_iff (by positivity)]
      linear_combination (-L ^ 2) * rt_sq
    · rw [cos_core T k _ _ _ h0 h1 h2 hq hL, div_eq_iff (by positivity)]
      linear_combination (-L ^ 2) * rt_sq
  refine Real.injOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ ?_
  show Real.cos (T.angleAt k) = _
  rw [hc, Real.cos_pi_div_three]

theorem ang_pi2 (T : Erdos634.Geometry.Tri) (k : Fin 3) (L : ℝ) (hL : 0 < L) (h0 : T.oppLen k = 2 * L)
    (h : (T.oppLen (k + 1) = L ∧ T.oppLen (k + 2) = rt * L) ∨ (T.oppLen (k + 1) = rt * L ∧ T.oppLen (k + 2) = L)) :
    T.angleAt k = Real.pi / 2 := by
  have hr := rt_pos
  have hp : 0 < rt * L := mul_pos hr hL
  have hc : Real.cos (T.angleAt k) = 0 := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [cos_core T k _ _ _ h0 h1 h2 hL hp]
      apply div_eq_zero_iff.mpr; left; linear_combination L ^ 2 * rt_sq
    · rw [cos_core T k _ _ _ h0 h1 h2 hp hL]
      apply div_eq_zero_iff.mpr; left; linear_combination L ^ 2 * rt_sq
  refine Real.injOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ ?_
  show Real.cos (T.angleAt k) = _
  rw [hc, Real.cos_pi_div_two]

/-! Points (side 6): P0 = (0,0), P1 = (6,0), P2 = (3, 3 sqrt 3), M = (3,0), F = (21/4, 3 sqrt 3 / 4) (foot of M on P2 P1). -/

theorem carrier_mk (x0 y0 x1 y1 x2 y2 : ℝ) (h : Erdos634.CertCoord.det3 x0 y0 x1 y1 x2 y2 ≠ 0) :
    (mkTri x0 y0 x1 y1 x2 y2 h).carrier = convexHull ℝ ({mkPt x0 y0, mkPt x1 y1, mkPt x2 y2} : Set Plane) := by
  unfold Erdos634.Geometry.Tri.carrier
  rw [mkTri_pts]
  congr 1
  ext p
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

theorem dA : Erdos634.CertCoord.det3 0 0 3 0 3 (3 * rt) ≠ 0 := by have := rt_pos; unfold Erdos634.CertCoord.det3; nlinarith
theorem dX : Erdos634.CertCoord.det3 3 0 3 (3 * rt) (21 / 4) (3 * rt / 4) ≠ 0 := by have := rt_pos; unfold Erdos634.CertCoord.det3; nlinarith
theorem dY : Erdos634.CertCoord.det3 3 0 (21 / 4) (3 * rt / 4) 6 0 ≠ 0 := by have := rt_pos; unfold Erdos634.CertCoord.det3; nlinarith

/-- Tile 0: the big half (0,0),(3,0),(3,3 sqrt 3); angles (pi/3, pi/2, pi/6). -/
noncomputable def TA : Erdos634.Geometry.Tri := mkTri 0 0 3 0 3 (3 * rt) dA
/-- Tile 1: M, P2, F; angles (pi/3, pi/6, pi/2). -/
noncomputable def TX : Erdos634.Geometry.Tri := mkTri 3 0 3 (3 * rt) (21 / 4) (3 * rt / 4) dX
/-- Tile 2: M, F, P1; angles (pi/6, pi/2, pi/3). -/
noncomputable def TY : Erdos634.Geometry.Tri := mkTri 3 0 (21 / 4) (3 * rt / 4) 6 0 dY

theorem A0 : TA.oppLen 0 = 3 * rt :=
  dsq _ _ _ _ _ (by have := rt_pos; positivity) (by ring)
theorem A1 : TA.oppLen 1 = 6 :=
  dsq _ _ _ _ _ (by norm_num) (by linear_combination 9 * rt_sq)
theorem A2 : TA.oppLen 2 = 3 :=
  dsq _ _ _ _ _ (by norm_num) (by norm_num)
theorem X0 : TX.oppLen 0 = 9 / 2 :=
  dsq _ _ _ _ _ (by norm_num) (by linear_combination (81 / 16) * rt_sq)
theorem X1 : TX.oppLen 1 = 3 * rt / 2 :=
  dsq _ _ _ _ _ (by have := rt_pos; positivity) (by linear_combination (-27 / 16) * rt_sq)
theorem X2 : TX.oppLen 2 = 3 * rt :=
  dsq _ _ _ _ _ (by have := rt_pos; positivity) (by ring)
theorem Y0 : TY.oppLen 0 = 3 / 2 :=
  dsq _ _ _ _ _ (by norm_num) (by linear_combination (9 / 16) * rt_sq)
theorem Y1 : TY.oppLen 1 = 3 :=
  dsq _ _ _ _ _ (by norm_num) (by norm_num)
theorem Y2 : TY.oppLen 2 = 3 * rt / 2 :=
  dsq _ _ _ _ _ (by have := rt_pos; positivity) (by linear_combination (-27 / 16) * rt_sq)

theorem aA0 : TA.angleAt 0 = Real.pi / 3 :=
  ang_pi3 TA 0 3 (by norm_num) (by rw [A0]; ring)
    (Or.inr ⟨by show TA.oppLen 1 = _; rw [A1]; norm_num, by show TA.oppLen 2 = _; rw [A2]⟩)
theorem aA1 : TA.angleAt 1 = Real.pi / 2 :=
  ang_pi2 TA 1 3 (by norm_num) (by rw [A1]; norm_num)
    (Or.inl ⟨by show TA.oppLen 2 = _; rw [A2], by show TA.oppLen 0 = _; rw [A0]; ring⟩)
theorem aA2 : TA.angleAt 2 = Real.pi / 6 :=
  ang_pi6 TA 2 3 (by norm_num) A2
    (Or.inl ⟨by show TA.oppLen 0 = _; rw [A0]; ring, by show TA.oppLen 1 = _; rw [A1]; norm_num⟩)

theorem aX0 : TX.angleAt 0 = Real.pi / 3 :=
  ang_pi3 TX 0 (3 * rt / 2) (by have := rt_pos; positivity) (by rw [X0]; linear_combination (-3 / 2) * rt_sq)
    (Or.inl ⟨by show TX.oppLen 1 = _; rw [X1], by show TX.oppLen 2 = _; rw [X2]; ring⟩)
theorem aX1 : TX.angleAt 1 = Real.pi / 6 :=
  ang_pi6 TX 1 (3 * rt / 2) (by have := rt_pos; positivity) X1
    (Or.inr ⟨by show TX.oppLen 2 = _; rw [X2]; ring, by show TX.oppLen 0 = _; rw [X0]; linear_combination (-3 / 2) * rt_sq⟩)
theorem aX2 : TX.angleAt 2 = Real.pi / 2 :=
  ang_pi2 TX 2 (3 * rt / 2) (by have := rt_pos; positivity) (by rw [X2]; ring)
    (Or.inr ⟨by show TX.oppLen 0 = _; rw [X0]; linear_combination (-3 / 2) * rt_sq, by show TX.oppLen 1 = _; rw [X1]⟩)

theorem aY0 : TY.angleAt 0 = Real.pi / 6 :=
  ang_pi6 TY 0 (3 / 2) (by norm_num) Y0
    (Or.inr ⟨by show TY.oppLen 1 = _; rw [Y1]; norm_num, by show TY.oppLen 2 = _; rw [Y2]; ring⟩)
theorem aY1 : TY.angleAt 1 = Real.pi / 2 :=
  ang_pi2 TY 1 (3 / 2) (by norm_num) (by rw [Y1]; norm_num)
    (Or.inr ⟨by show TY.oppLen 2 = _; rw [Y2]; ring, by show TY.oppLen 0 = _; rw [Y0]⟩)
theorem aY2 : TY.angleAt 2 = Real.pi / 3 :=
  ang_pi3 TY 2 (3 / 2) (by norm_num) (by rw [Y2]; ring)
    (Or.inl ⟨by show TY.oppLen 0 = _; rw [Y0], by show TY.oppLen 1 = _; rw [Y1]; norm_num⟩)

/-! Geometry of the cut. -/

noncomputable abbrev p0 : Plane := mkPt 0 0
noncomputable abbrev p1 : Plane := mkPt 6 0
noncomputable abbrev p2 : Plane := mkPt 3 (3 * rt)
noncomputable abbrev pM : Plane := mkPt 3 0
noncomputable abbrev pF : Plane := mkPt (21 / 4) (3 * rt / 4)

theorem hM : pM = (1 - (1 / 2 : ℝ)) • p0 + (1 / 2 : ℝ) • p1 := by
  ext i; fin_cases i <;> simp [mkPt_zero, mkPt_one] <;> norm_num
theorem hF : pF = (1 - (3 / 4 : ℝ)) • p2 + (3 / 4 : ℝ) • p1 := by
  ext i; fin_cases i <;> simp [mkPt_zero, mkPt_one] <;> ring

theorem hullperm (a b c d e f : Plane) (h : ∀ x, (x = a ∨ x = b ∨ x = c) ↔ (x = d ∨ x = e ∨ x = f)) :
    ({a, b, c} : Set Plane) = {d, e, f} := by
  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; exact h x

theorem cev1 : convexHull ℝ ({p0, p2, pM} : Set Plane) ∪ convexHull ℝ ({pM, p2, p1} : Set Plane)
    = convexHull ℝ ({p0, p2, p1} : Set Plane) :=
  Erdos634.Draft.BeesonMap30a.cevian_union (by norm_num) (by norm_num) hM
theorem cev2 : convexHull ℝ ({p2, pM, pF} : Set Plane) ∪ convexHull ℝ ({pF, pM, p1} : Set Plane)
    = convexHull ℝ ({p2, pM, p1} : Set Plane) :=
  Erdos634.Draft.BeesonMap30a.cevian_union (by norm_num) (by norm_num) hF

theorem carrA : TA.carrier = convexHull ℝ ({p0, pM, p2} : Set Plane) := carrier_mk _ _ _ _ _ _ _
theorem carrX : TX.carrier = convexHull ℝ ({pM, p2, pF} : Set Plane) := carrier_mk _ _ _ _ _ _ _
theorem carrY : TY.carrier = convexHull ℝ ({pM, pF, p1} : Set Plane) := carrier_mk _ _ _ _ _ _ _
theorem carrE : EqT.carrier = convexHull ℝ ({p0, p1, p2} : Set Plane) := carrier_mk _ _ _ _ _ _ _

theorem cover : TA.carrier ∪ TX.carrier ∪ TY.carrier = EqT.carrier := by
  rw [carrA, carrX, carrY, carrE]
  have e1 : ({p0, pM, p2} : Set Plane) = {p0, p2, pM} := hullperm _ _ _ _ _ _ (fun x => by tauto)
  have e2 : ({pM, p2, pF} : Set Plane) = {p2, pM, pF} := hullperm _ _ _ _ _ _ (fun x => by tauto)
  have e3 : ({pM, pF, p1} : Set Plane) = {pF, pM, p1} := hullperm _ _ _ _ _ _ (fun x => by tauto)
  have e4 : ({p0, p1, p2} : Set Plane) = {p0, p2, p1} := hullperm _ _ _ _ _ _ (fun x => by tauto)
  have e5 : ({pM, p2, p1} : Set Plane) = {p2, pM, p1} := hullperm _ _ _ _ _ _ (fun x => by tauto)
  have c1 := cev1
  rw [e5] at c1
  rw [e1, e2, e3, e4, Set.union_assoc, cev2, c1]


/-! Separating lines.  `f1` = line x = 3 (through M, P2): A on the `>= 0` side, X and Y on the `<= 0` side.
`f2` = line M F: X on the `>= 0` side, Y on the `<= 0` side. -/

noncomputable abbrev f1 : Plane →ᵃ[ℝ] ℝ := lineFun 3 0 3 (3 * rt)
noncomputable abbrev f2 : Plane →ᵃ[ℝ] ℝ := lineFun 3 0 (21 / 4) (3 * rt / 4)

theorem f1_ne : f1.linear ≠ 0 := lineFun_linear_ne_zero (Or.inr (by have := rt_pos; intro h; linarith))
theorem f2_ne : f2.linear ≠ 0 := lineFun_linear_ne_zero (Or.inl (by norm_num))

theorem disj_AX : Disjoint (interior TA.carrier) (interior TX.carrier) := by
  have hr := rt_pos
  refine (interiors_disjoint_of_cut f1 f1_ne (S1 := TX.carrier) (S2 := TA.carrier) ?_ ?_).symm
  · rw [carrX]; apply Erdos634.Draft.BeesonMap30a.hull_le_zero
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> simp [lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith
  · rw [carrA]; apply hull_subset_halfplane
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> simp [lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith

theorem disj_AY : Disjoint (interior TA.carrier) (interior TY.carrier) := by
  have hr := rt_pos
  refine (interiors_disjoint_of_cut f1 f1_ne (S1 := TY.carrier) (S2 := TA.carrier) ?_ ?_).symm
  · rw [carrY]; apply Erdos634.Draft.BeesonMap30a.hull_le_zero
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> simp [lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith
  · rw [carrA]; apply hull_subset_halfplane
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> simp [lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith

theorem disj_YX : Disjoint (interior TY.carrier) (interior TX.carrier) := by
  have hr := rt_pos
  refine interiors_disjoint_of_cut f2 f2_ne ?_ ?_
  · rw [carrY]; apply Erdos634.Draft.BeesonMap30a.hull_le_zero
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> simp [lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith
  · rw [carrX]; apply hull_subset_halfplane
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> simp [lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith

/-- **The witness.**  A `SimRD 3` of the equilateral triangle `EqT`: tiles `TA, TX, TY` (all 30-60-90, hypotenuses 6, 3 sqrt 3, 3), model `TA`. -/
noncomputable def D3 : SimRD 3 where
  region := EqT.carrier
  tile := ![TA, TX, TY]
  covers := by
    rw [← cover]
    ext x
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact Or.inl (Or.inl hi)
      · exact Or.inl (Or.inr hi)
      · exact Or.inr hi
    · rintro ((h | h) | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
  interiors_disjoint := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact disj_AX
    · exact disj_AY
    · exact disj_AX.symm
    · exact absurd rfl hij
    · exact disj_YX.symm
    · exact disj_AY.symm
    · exact disj_YX
    · exact absurd rfl hij
  model := TA
  angles_match := by
    intro i
    fin_cases i
    · exact ⟨Equiv.refl _, fun v => rfl⟩
    · refine ⟨Equiv.swap 1 2, fun v => ?_⟩
      fin_cases v
      · show TA.angleAt (Equiv.swap (1 : Fin 3) 2 0) = TX.angleAt 0
        rw [show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide, aA0, aX0]
      · show TA.angleAt (Equiv.swap (1 : Fin 3) 2 1) = TX.angleAt 1
        rw [show Equiv.swap (1 : Fin 3) 2 1 = 2 by decide, aA2, aX1]
      · show TA.angleAt (Equiv.swap (1 : Fin 3) 2 2) = TX.angleAt 2
        rw [show Equiv.swap (1 : Fin 3) 2 2 = 1 by decide, aA1, aX2]
    · refine ⟨Equiv.swap 0 2, fun v => ?_⟩
      fin_cases v
      · show TA.angleAt (Equiv.swap (0 : Fin 3) 2 0) = TY.angleAt 0
        rw [show Equiv.swap (0 : Fin 3) 2 0 = 2 by decide, aA2, aY0]
      · show TA.angleAt (Equiv.swap (0 : Fin 3) 2 1) = TY.angleAt 1
        rw [show Equiv.swap (0 : Fin 3) 2 1 = 1 by decide, aA1, aY1]
      · show TA.angleAt (Equiv.swap (0 : Fin 3) 2 2) = TY.angleAt 2
        rw [show Equiv.swap (0 : Fin 3) 2 2 = 0 by decide, aA0, aY2]

/-- **Non-vacuity of `thm54_similar` with several pieces of different scale and a non-equilateral tile.** -/
theorem thm54_witness3 :
    ∃ l : Fin 3, D3.model.angleAt l = Real.pi / 3 ∨ D3.model.angleAt l = 2 * Real.pi / 3 :=
  Erdos634.Draft.LaczFormal.T51i5.thm54_similar D3 EqT rfl eq_angle

/-- The witness really has three pieces of three different scales (hypotenuses 6, 3 sqrt 3, 3) and a tile that is not equilateral. -/
theorem D3_features :
    TA.oppLen 1 ≠ TX.oppLen 2 ∧ TX.oppLen 2 ≠ TY.oppLen 1 ∧ TA.oppLen 1 ≠ TY.oppLen 1 ∧ D3.model.angleAt 1 ≠ D3.model.angleAt 0 := by
  have hr := rt_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [A1, X2]; intro h; nlinarith [rt_sq]
  · rw [X2, Y1]; intro h; nlinarith [rt_sq]
  · rw [A1, Y1]; norm_num
  · show TA.angleAt 1 ≠ TA.angleAt 0
    rw [aA1, aA0]; intro h; linarith [Real.pi_pos]

end Erdos634.Draft.LaczFormal.W1

#print axioms Erdos634.Draft.LaczFormal.W1.thm54_witness3
#print axioms Erdos634.Draft.LaczFormal.W1.D3_features
