-- Draft/LaczFormalDM140W6.lean -- Laczkovich (Discrete Math. 140 (1995)) Thm 5.1, residue tile (4,10,10)/24: a MULTI-TILE witness for `T51i3.hkill_geo`.
--   Any triangle is cut by its three midpoints into four triangles similar to it (three homothetic copies at the corners, one point-reflected copy in the middle).
--   Here `Tiso` = (0,0),(2,0),(1,2+sqrt 3) (angles 5pi/12,5pi/12,pi/6) is cut into FOUR tiles `V0..V3`, all similar to `Tiso` with side ratio 1/2; model = `Tiso`.
--   `Dmid : SimRD 4` is real (cover and interior-disjointness proved).  `hkill_witness_multi` is `W3.hkill_witness` with `oneTile Tiso` replaced by `Dmid`.
--   Satisfied for real: region = carrier, hbase/hup, hTF (cotangent field of the model), model angles pi/24 multiples, residue clause.  Still arithmetic (as in `hkill_geo`'s own statement):
--   the corner counts `c` enter only through `hAe` (they are not tied to the dissection in this statement).
-- NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 5.1), Beeson-Zhang (SimRD), Beeson-Rosu, Paliy.
import Erdos634.Draft.LaczFormalDM140W3
import Erdos634.Draft.LaczFormalDM140W5

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.CertCoord Erdos634.CertGeom Erdos634.GlueCut
open Erdos634.Draft.SumTwoSquares Erdos634.Draft.LaczFormal.RG Erdos634.Draft.LaczFormal.T51j4 Erdos634.Draft.LaczFormal.W1
open Erdos634.Draft.LaczFormal.W3
open Erdos634.Draft.LaczFormal4 (T3)
open Erdos634.Laczkovich.L1990H (modelAngles)
open Erdos634.Laczkovich.L23W (cotFieldS)
open Erdos634.Draft.LaczFormal4.T51d (Resid)

namespace Erdos634.Draft.LaczFormal.W6

theorem cover_gen {q0 q1 q2 qA qB qC qX : Plane}
    (hA : qA = (1 - (1 / 2 : ℝ)) • q0 + (1 / 2 : ℝ) • q1) (hC : qC = (1 - (1 / 2 : ℝ)) • q0 + (1 / 2 : ℝ) • q2)
    (hB : qB = (1 - (1 / 2 : ℝ)) • q2 + (1 / 2 : ℝ) • q1) (hX1 : qX = (1 - (1 / 2 : ℝ)) • qC + (1 / 2 : ℝ) • qB)
    (hX2 : qX = (1 - (1 / 2 : ℝ)) • qA + (1 / 2 : ℝ) • q2) :
    convexHull ℝ ({q0, qA, qC} : Set Plane) ∪ convexHull ℝ ({q1, qB, qA} : Set Plane) ∪ convexHull ℝ ({q2, qC, qB} : Set Plane)
      ∪ convexHull ℝ ({qA, qB, qC} : Set Plane) = convexHull ℝ ({q0, q1, q2} : Set Plane) := by
  apply Set.Subset.antisymm
  · intro x hx
    simp only [Set.mem_union] at hx
    have hsub : ∀ (T : Set Plane), T ⊆ convexHull ℝ ({q0, q1, q2} : Set Plane) →
        convexHull ℝ T ⊆ convexHull ℝ ({q0, q1, q2} : Set Plane) := fun T h => W5.hull_sub T _ h
    have m := W5.mem_hull3 q0 q1 q2
    have mA : qA ∈ convexHull ℝ ({q0, q1, q2} : Set Plane) := W5.seg_mem (by norm_num) (by norm_num) hA _ m.1 m.2.1
    have mC : qC ∈ convexHull ℝ ({q0, q1, q2} : Set Plane) := W5.seg_mem (by norm_num) (by norm_num) hC _ m.1 m.2.2
    have mB : qB ∈ convexHull ℝ ({q0, q1, q2} : Set Plane) := W5.seg_mem (by norm_num) (by norm_num) hB _ m.2.2 m.2.1
    rcases hx with ((h | h) | h) | h
    · exact W5.sub3 q0 qA qC _ m.1 mA mC h
    · exact W5.sub3 q1 qB qA _ m.2.1 mB mA h
    · exact W5.sub3 q2 qC qB _ m.2.2 mC mB h
    · exact W5.sub3 qA qB qC _ mA mB mC h
  · -- F = hull(q0,q2,qA) ∪ hull(qA,q2,q1); the first = U0 ∪ hull(qC,qA,q2); the second = U1' ∪ ...
    have c1 : convexHull ℝ ({q0, q2, qA} : Set Plane) ∪ convexHull ℝ ({qA, q2, q1} : Set Plane)
        = convexHull ℝ ({q0, q2, q1} : Set Plane) :=
      Erdos634.Draft.BeesonMap30a.cevian_union (by norm_num) (by norm_num) hA
    have e1 : ({q0, q1, q2} : Set Plane) = {q0, q2, q1} := hullperm _ _ _ _ _ _ (fun x => by tauto)
    have c2 : convexHull ℝ ({q0, qA, qC} : Set Plane) ∪ convexHull ℝ ({qC, qA, q2} : Set Plane)
        = convexHull ℝ ({q0, qA, q2} : Set Plane) :=
      Erdos634.Draft.BeesonMap30a.cevian_union (by norm_num) (by norm_num) hC
    have c3 : convexHull ℝ ({q2, qA, qB} : Set Plane) ∪ convexHull ℝ ({qB, qA, q1} : Set Plane)
        = convexHull ℝ ({q2, qA, q1} : Set Plane) :=
      Erdos634.Draft.BeesonMap30a.cevian_union (by norm_num) (by norm_num) hB
    have c4 : convexHull ℝ ({qC, qA, qX} : Set Plane) ∪ convexHull ℝ ({qX, qA, qB} : Set Plane)
        = convexHull ℝ ({qC, qA, qB} : Set Plane) :=
      Erdos634.Draft.BeesonMap30a.cevian_union (by norm_num) (by norm_num) hX1
    have c5 : convexHull ℝ ({qA, qC, qX} : Set Plane) ∪ convexHull ℝ ({qX, qC, q2} : Set Plane)
        = convexHull ℝ ({qA, qC, q2} : Set Plane) :=
      Erdos634.Draft.BeesonMap30a.cevian_union (by norm_num) (by norm_num) hX2
    have c6 : convexHull ℝ ({qA, qB, qX} : Set Plane) ∪ convexHull ℝ ({qX, qB, q2} : Set Plane)
        = convexHull ℝ ({qA, qB, q2} : Set Plane) :=
      Erdos634.Draft.BeesonMap30a.cevian_union (by norm_num) (by norm_num) hX2
    have m3 := W5.mem_hull3 qA qB qC
    have m2 := W5.mem_hull3 q2 qC qB
    have mX3 : qX ∈ convexHull ℝ ({qA, qB, qC} : Set Plane) := W5.seg_mem (by norm_num) (by norm_num) hX1 _ m3.2.2 m3.2.1
    have mX2 : qX ∈ convexHull ℝ ({q2, qC, qB} : Set Plane) := W5.seg_mem (by norm_num) (by norm_num) hX1 _ m2.2.1 m2.2.2
    have Q1sub : ∀ x, x ∈ convexHull ℝ ({qA, qC, q2} : Set Plane) →
        x ∈ convexHull ℝ ({q2, qC, qB} : Set Plane) ∨ x ∈ convexHull ℝ ({qA, qB, qC} : Set Plane) := by
      intro x hx
      rw [← c5] at hx
      rcases hx with h | h
      · right; exact W5.sub3 qA qC qX _ m3.1 m3.2.2 mX3 h
      · left; exact W5.sub3 qX qC q2 _ mX2 m2.2.1 m2.1 h
    have Q2sub : ∀ x, x ∈ convexHull ℝ ({qA, qB, q2} : Set Plane) →
        x ∈ convexHull ℝ ({q2, qC, qB} : Set Plane) ∨ x ∈ convexHull ℝ ({qA, qB, qC} : Set Plane) := by
      intro x hx
      rw [← c6] at hx
      rcases hx with h | h
      · right; exact W5.sub3 qA qB qX _ m3.1 m3.2.1 mX3 h
      · left; exact W5.sub3 qX qB q2 _ mX2 m2.2.2 m2.1 h
    have s1 : ({q0, q2, qA} : Set Plane) = {q0, qA, q2} := hullperm _ _ _ _ _ _ (fun x => by tauto)
    have s2 : ({qC, qA, q2} : Set Plane) = {qA, qC, q2} := hullperm _ _ _ _ _ _ (fun x => by tauto)
    have s3 : ({qA, q2, q1} : Set Plane) = {q2, qA, q1} := hullperm _ _ _ _ _ _ (fun x => by tauto)
    have s4 : ({qB, qA, q1} : Set Plane) = {q1, qB, qA} := hullperm _ _ _ _ _ _ (fun x => by tauto)
    have s5 : ({q2, qA, qB} : Set Plane) = {qA, qB, q2} := hullperm _ _ _ _ _ _ (fun x => by tauto)
    intro x hx
    rw [e1, ← c1] at hx
    simp only [Set.mem_union]
    rcases hx with hL | hR
    · rw [s1, ← c2, s2] at hL
      rcases hL with h | h
      · exact Or.inl (Or.inl (Or.inl h))
      · rcases Q1sub x h with h' | h'
        · exact Or.inl (Or.inr h')
        · exact Or.inr h'
    · rw [s3, ← c3, s4, s5] at hR
      rcases hR with h | h
      · rcases Q2sub x h with h' | h'
        · exact Or.inl (Or.inr h')
        · exact Or.inr h'
      · exact Or.inl (Or.inl (Or.inr h))

theorem scale_ang (T T' : Erdos634.Geometry.Tri) (s : Fin 3) (hl : ∀ k, T'.oppLen k = 1 / 2 * T.oppLen (k + s))
    (hp : ∀ k, 0 < T.oppLen k) (k : Fin 3) : T'.angleAt k = T.angleAt (k + s) := by
  have e1 : T'.oppLen (k + 1) = 1 / 2 * T.oppLen (k + s + 1) := by rw [hl]; congr 2; abel
  have e2 : T'.oppLen (k + 2) = 1 / 2 * T.oppLen (k + s + 2) := by rw [hl]; congr 2; abel
  have p1 := hp (k + s + 1)
  have p2 := hp (k + s + 2)
  have p0 := hp (k + s)
  have h1 := cos_core T' k _ _ _ rfl rfl rfl (by show 0 < T'.oppLen (k + 1); rw [e1]; positivity) (by show 0 < T'.oppLen (k + 2); rw [e2]; positivity)
  have h2 := cos_core T (k + s) _ _ _ rfl rfl rfl p1 p2
  refine Real.injOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
    ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩ ?_
  show Real.cos (T'.angleAt k) = Real.cos (T.angleAt (k + s))
  rw [h1, h2, hl k, e1, e2]
  field_simp

theorem hpos : ∀ k, 0 < Tiso.oppLen k := by
  have := sq'_pos
  intro k; fin_cases k
  · show 0 < Tiso.oppLen 0; rw [I0]; exact this
  · show 0 < Tiso.oppLen 1; rw [I1]; exact this
  · show 0 < Tiso.oppLen 2; rw [I2]; norm_num

theorem detV0 : Erdos634.CertCoord.det3 0 0 1 0 (1 / 2) (1 + rt / 2) ≠ 0 := by have := rt_pos; unfold Erdos634.CertCoord.det3; nlinarith
noncomputable def V0 : Erdos634.Geometry.Tri := mkTri 0 0 1 0 (1 / 2) (1 + rt / 2) detV0
theorem sideV0 : ∀ k, V0.oppLen k = 1 / 2 * Tiso.oppLen (k + (0 : Fin 3)) := by
  have hq := sq'_pos
  intro k; fin_cases k
  · show V0.oppLen 0 = 1 / 2 * Tiso.oppLen 0
    rw [I0]; exact dsq _ _ _ _ _ (by positivity) (by rw [mul_pow, sq'_sq]; nlinarith [rt_sq])
  · show V0.oppLen 1 = 1 / 2 * Tiso.oppLen 1
    rw [I1]; exact dsq _ _ _ _ _ (by positivity) (by rw [mul_pow, sq'_sq]; nlinarith [rt_sq])
  · show V0.oppLen 2 = 1 / 2 * Tiso.oppLen 2
    rw [I2]; exact dsq _ _ _ _ _ (by norm_num) (by nlinarith [rt_sq])
theorem angV0 (k : Fin 3) : V0.angleAt k = Tiso.angleAt (k + (0 : Fin 3)) := scale_ang Tiso V0 0 sideV0 hpos k

theorem detV1 : Erdos634.CertCoord.det3 2 0 (3 / 2) (1 + rt / 2) 1 0 ≠ 0 := by have := rt_pos; unfold Erdos634.CertCoord.det3; nlinarith
noncomputable def V1 : Erdos634.Geometry.Tri := mkTri 2 0 (3 / 2) (1 + rt / 2) 1 0 detV1
theorem sideV1 : ∀ k, V1.oppLen k = 1 / 2 * Tiso.oppLen (k + (1 : Fin 3)) := by
  have hq := sq'_pos
  intro k; fin_cases k
  · show V1.oppLen 0 = 1 / 2 * Tiso.oppLen 1
    rw [I1]; exact dsq _ _ _ _ _ (by positivity) (by rw [mul_pow, sq'_sq]; nlinarith [rt_sq])
  · show V1.oppLen 1 = 1 / 2 * Tiso.oppLen 2
    rw [I2]; exact dsq _ _ _ _ _ (by norm_num) (by nlinarith [rt_sq])
  · show V1.oppLen 2 = 1 / 2 * Tiso.oppLen 0
    rw [I0]; exact dsq _ _ _ _ _ (by positivity) (by rw [mul_pow, sq'_sq]; nlinarith [rt_sq])
theorem angV1 (k : Fin 3) : V1.angleAt k = Tiso.angleAt (k + (1 : Fin 3)) := scale_ang Tiso V1 1 sideV1 hpos k

theorem detV2 : Erdos634.CertCoord.det3 1 (2 + rt) (1 / 2) (1 + rt / 2) (3 / 2) (1 + rt / 2) ≠ 0 := by have := rt_pos; unfold Erdos634.CertCoord.det3; nlinarith
noncomputable def V2 : Erdos634.Geometry.Tri := mkTri 1 (2 + rt) (1 / 2) (1 + rt / 2) (3 / 2) (1 + rt / 2) detV2
theorem sideV2 : ∀ k, V2.oppLen k = 1 / 2 * Tiso.oppLen (k + (2 : Fin 3)) := by
  have hq := sq'_pos
  intro k; fin_cases k
  · show V2.oppLen 0 = 1 / 2 * Tiso.oppLen 2
    rw [I2]; exact dsq _ _ _ _ _ (by norm_num) (by nlinarith [rt_sq])
  · show V2.oppLen 1 = 1 / 2 * Tiso.oppLen 0
    rw [I0]; exact dsq _ _ _ _ _ (by positivity) (by rw [mul_pow, sq'_sq]; nlinarith [rt_sq])
  · show V2.oppLen 2 = 1 / 2 * Tiso.oppLen 1
    rw [I1]; exact dsq _ _ _ _ _ (by positivity) (by rw [mul_pow, sq'_sq]; nlinarith [rt_sq])
theorem angV2 (k : Fin 3) : V2.angleAt k = Tiso.angleAt (k + (2 : Fin 3)) := scale_ang Tiso V2 2 sideV2 hpos k

theorem detV3 : Erdos634.CertCoord.det3 1 0 (3 / 2) (1 + rt / 2) (1 / 2) (1 + rt / 2) ≠ 0 := by have := rt_pos; unfold Erdos634.CertCoord.det3; nlinarith
noncomputable def V3 : Erdos634.Geometry.Tri := mkTri 1 0 (3 / 2) (1 + rt / 2) (1 / 2) (1 + rt / 2) detV3
theorem sideV3 : ∀ k, V3.oppLen k = 1 / 2 * Tiso.oppLen (k + (2 : Fin 3)) := by
  have hq := sq'_pos
  intro k; fin_cases k
  · show V3.oppLen 0 = 1 / 2 * Tiso.oppLen 2
    rw [I2]; exact dsq _ _ _ _ _ (by norm_num) (by nlinarith [rt_sq])
  · show V3.oppLen 1 = 1 / 2 * Tiso.oppLen 0
    rw [I0]; exact dsq _ _ _ _ _ (by positivity) (by rw [mul_pow, sq'_sq]; nlinarith [rt_sq])
  · show V3.oppLen 2 = 1 / 2 * Tiso.oppLen 1
    rw [I1]; exact dsq _ _ _ _ _ (by positivity) (by rw [mul_pow, sq'_sq]; nlinarith [rt_sq])
theorem angV3 (k : Fin 3) : V3.angleAt k = Tiso.angleAt (k + (2 : Fin 3)) := scale_ang Tiso V3 2 sideV3 hpos k

noncomputable abbrev r0 : Plane := mkPt 0 0
noncomputable abbrev r1 : Plane := mkPt 2 0
noncomputable abbrev r2 : Plane := mkPt 1 (2 + rt)
noncomputable abbrev rA : Plane := mkPt 1 0
noncomputable abbrev rB : Plane := mkPt (3 / 2) (1 + rt / 2)
noncomputable abbrev rC : Plane := mkPt (1 / 2) (1 + rt / 2)
noncomputable abbrev rX : Plane := mkPt 1 (1 + rt / 2)

theorem gA : rA = (1 - (1 / 2 : ℝ)) • r0 + (1 / 2 : ℝ) • r1 := by ext i; fin_cases i <;> simp [mkPt_zero, mkPt_one] <;> norm_num
theorem gC : rC = (1 - (1 / 2 : ℝ)) • r0 + (1 / 2 : ℝ) • r2 := by ext i; fin_cases i <;> simp [mkPt_zero, mkPt_one] <;> ring
theorem gB : rB = (1 - (1 / 2 : ℝ)) • r2 + (1 / 2 : ℝ) • r1 := by ext i; fin_cases i <;> simp [mkPt_zero, mkPt_one] <;> ring
theorem gX1 : rX = (1 - (1 / 2 : ℝ)) • rC + (1 / 2 : ℝ) • rB := by ext i; fin_cases i <;> simp [mkPt_zero, mkPt_one] <;> ring
theorem gX2 : rX = (1 - (1 / 2 : ℝ)) • rA + (1 / 2 : ℝ) • r2 := by ext i; fin_cases i <;> simp [mkPt_zero, mkPt_one] <;> ring

theorem cV0 : V0.carrier = convexHull ℝ ({r0, rA, rC} : Set Plane) := carrier_mk _ _ _ _ _ _ _
theorem cV1 : V1.carrier = convexHull ℝ ({r1, rB, rA} : Set Plane) := carrier_mk _ _ _ _ _ _ _
theorem cV2 : V2.carrier = convexHull ℝ ({r2, rC, rB} : Set Plane) := carrier_mk _ _ _ _ _ _ _
theorem cV3 : V3.carrier = convexHull ℝ ({rA, rB, rC} : Set Plane) := carrier_mk _ _ _ _ _ _ _
theorem cT : Tiso.carrier = convexHull ℝ ({r0, r1, r2} : Set Plane) := carrier_mk _ _ _ _ _ _ _

theorem coverV : V0.carrier ∪ V1.carrier ∪ V2.carrier ∪ V3.carrier = Tiso.carrier := by
  rw [cV0, cV1, cV2, cV3, cT]; exact cover_gen gA gC gB gX1 gX2

noncomputable abbrev gAC : Plane →ᵃ[ℝ] ℝ := lineFun 1 0 (1 / 2) (1 + rt / 2)
noncomputable abbrev gAB : Plane →ᵃ[ℝ] ℝ := lineFun 1 0 (3 / 2) (1 + rt / 2)
noncomputable abbrev gCB : Plane →ᵃ[ℝ] ℝ := lineFun (1 / 2) (1 + rt / 2) (3 / 2) (1 + rt / 2)
noncomputable abbrev gX3 : Plane →ᵃ[ℝ] ℝ := lineFun 1 0 1 (2 + rt)
theorem gAC_ne : gAC.linear ≠ 0 := lineFun_linear_ne_zero (Or.inl (by norm_num))
theorem gAB_ne : gAB.linear ≠ 0 := lineFun_linear_ne_zero (Or.inl (by norm_num))
theorem gCB_ne : gCB.linear ≠ 0 := lineFun_linear_ne_zero (Or.inl (by norm_num))
theorem gX3_ne : gX3.linear ≠ 0 := lineFun_linear_ne_zero (Or.inr (by have := rt_pos; intro h; linarith))

theorem dv03 : Disjoint (interior V0.carrier) (interior V3.carrier) := by
  rw [cV0, cV3]; refine W5.sepV gAC gAC_ne _ _ ?_
  exact Or.inr ⟨(by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx; rcases hx with rfl | rfl | rfl <;> simp [lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [rt_pos, rt_sq]), (by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx; rcases hx with rfl | rfl | rfl <;> simp [lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [rt_pos, rt_sq])⟩
theorem dv02 : Disjoint (interior V0.carrier) (interior V2.carrier) := by
  rw [cV0, cV2]; refine W5.sepV gAC gAC_ne _ _ ?_
  exact Or.inr ⟨(by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx; rcases hx with rfl | rfl | rfl <;> simp [lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [rt_pos, rt_sq]), (by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx; rcases hx with rfl | rfl | rfl <;> simp [lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [rt_pos, rt_sq])⟩
theorem dv13 : Disjoint (interior V1.carrier) (interior V3.carrier) := by
  rw [cV1, cV3]; refine W5.sepV gAB gAB_ne _ _ ?_
  exact Or.inl ⟨(by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx; rcases hx with rfl | rfl | rfl <;> simp [lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [rt_pos, rt_sq]), (by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx; rcases hx with rfl | rfl | rfl <;> simp [lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [rt_pos, rt_sq])⟩
theorem dv12 : Disjoint (interior V1.carrier) (interior V2.carrier) := by
  rw [cV1, cV2]; refine W5.sepV gAB gAB_ne _ _ ?_
  exact Or.inl ⟨(by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx; rcases hx with rfl | rfl | rfl <;> simp [lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [rt_pos, rt_sq]), (by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx; rcases hx with rfl | rfl | rfl <;> simp [lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [rt_pos, rt_sq])⟩
theorem dv23 : Disjoint (interior V2.carrier) (interior V3.carrier) := by
  rw [cV2, cV3]; refine W5.sepV gCB gCB_ne _ _ ?_
  exact Or.inr ⟨(by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx; rcases hx with rfl | rfl | rfl <;> simp [lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [rt_pos, rt_sq]), (by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx; rcases hx with rfl | rfl | rfl <;> simp [lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [rt_pos, rt_sq])⟩
theorem dv01 : Disjoint (interior V0.carrier) (interior V1.carrier) := by
  rw [cV0, cV1]; refine W5.sepV gX3 gX3_ne _ _ ?_
  exact Or.inr ⟨(by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx; rcases hx with rfl | rfl | rfl <;> simp [lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [rt_pos, rt_sq]), (by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx; rcases hx with rfl | rfl | rfl <;> simp [lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [rt_pos, rt_sq])⟩

/-- **A REAL 4-tile `SimRD` of `Tiso`** (midpoint cut), model `Tiso`. -/
noncomputable def Dmid : SimRD 4 where
  region := Tiso.carrier
  tile := ![V0, V1, V2, V3]
  covers := by
    rw [← coverV]
    ext x
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact Or.inl (Or.inl (Or.inl hi))
      · exact Or.inl (Or.inl (Or.inr hi))
      · exact Or.inl (Or.inr hi)
      · exact Or.inr hi
    · rintro (((h | h) | h) | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
  interiors_disjoint := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact dv01 | exact dv01.symm | exact dv02 | exact dv02.symm | exact dv03 | exact dv03.symm | exact dv12 | exact dv12.symm | exact dv13 | exact dv13.symm | exact dv23 | exact dv23.symm
  model := Tiso
  angles_match := by
    intro i
    fin_cases i
    · exact ⟨Equiv.addRight (0 : Fin 3), fun v => (angV0 v).symm⟩
    · exact ⟨Equiv.addRight (1 : Fin 3), fun v => (angV1 v).symm⟩
    · exact ⟨Equiv.addRight (2 : Fin 3), fun v => (angV2 v).symm⟩
    · exact ⟨Equiv.addRight (2 : Fin 3), fun v => (angV3 v).symm⟩

theorem hTFmid : ∀ (k : Fin 3) (v : Fin 2), Tiso.pts k v ∈ cotFieldS (modelAngles Dmid.model) := fun k v => hTFi k v

/-- **`hkill_geo` on a REAL 4-tile dissection of `Tiso` (midpoint cut; tiles similar to `Tiso`, model `Tiso`).**  The conclusion `T3` is then exactly what the theorem delivers. -/
theorem hkill_witness_multi :
    T3 (Tiso.angleAt 0) (Tiso.angleAt 1) (Tiso.angleAt 2)
      (Dmid.model.angleAt 2)
      (Dmid.model.angleAt 0)
      (Dmid.model.angleAt 1) := by
  have hc := @Erdos634.Draft.LaczFormal.T51i3.hkill_geo 4 Dmid (by norm_num) Tiso rfl
    (by simp [Tiso, mkPt_one]) (by have := rt_pos; simp [Tiso, mkPt_one]; linarith) hTFmid
    (n := 24) (by norm_num) ![10, 10, 4]
    (by
      intro l
      fin_cases l
      · show Tiso.angleAt 0 = _
        rw [angI0]; simp; ring
      · show Tiso.angleAt 1 = _
        rw [angI1]; simp; ring
      · show Tiso.angleAt 2 = _
        rw [angI2]; simp; ring)
    (fun i => Tiso.angleAt i) (Equiv.refl _) (fun i => rfl) (Erdos634.Laczkovich9.angle_sum3 Tiso)
    cI 2 0 1 (by decide) (by decide) (by decide)
    (by
      intro i
      fin_cases i
      · show Tiso.angleAt 0 = _
        simp [cI]; rfl
      · show Tiso.angleAt 1 = _
        simp [cI]; exact angI01.symm
      · show Tiso.angleAt 2 = _
        simp [cI]; rfl)
    (by
      refine ⟨by simp, Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp, by simp⟩)))⟩)
  simpa using hc


end Erdos634.Draft.LaczFormal.W6

#print axioms Erdos634.Draft.LaczFormal.W6.hkill_witness_multi
