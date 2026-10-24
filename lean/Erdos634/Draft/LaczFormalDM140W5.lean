-- Draft/LaczFormalDM140W5.lean -- Laczkovich (Discrete Math. 140 (1995)) Thm 5.1, case (3,0): a GEOMETRIC `SimRD 4` of the side-6 equilateral triangle `EqT`
--   by the FOUR equilateral tiles of side 3 (the midpoint cut).  Model = one tile (angles pi/3,pi/3,pi/3).  Each target corner is a vertex of exactly one tile
--   (corner tiles T0,T1,T2, tile vertex 0 at the corner); the central tile T3 touches no target corner.  Every hypothesis of `thm54_similar` / `thm51_similar_printed`
--   holds for real on this dissection.
-- NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thms 5.1, 5.4), Beeson-Zhang (SimRD, cevian gluing), Beeson-Rosu, Paliy.
import Erdos634.Draft.LaczFormalDM140W1
import Erdos634.Draft.LaczFormalDM140T51p0
import Erdos634.Draft.LaczFormalDM140W4

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.CertCoord Erdos634.CertGeom Erdos634.GlueCut
open Erdos634.Draft.SumTwoSquares Erdos634.Draft.LaczFormal.RG Erdos634.Draft.LaczFormal.T51j4 Erdos634.Draft.LaczFormal.W1

namespace Erdos634.Draft.LaczFormal.W5

theorem ang_eq3 (T : Erdos634.Geometry.Tri) (h0 : T.oppLen 0 = 3) (h1 : T.oppLen 1 = 3) (h2 : T.oppLen 2 = 3) (k : Fin 3) :
    T.angleAt k = Real.pi / 3 := by
  have hc : Real.cos (T.angleAt k) = 1 / 2 := by
    have h : ∀ j, T.oppLen j = 3 := by intro j; fin_cases j <;> assumption
    rw [cos_core T k 3 3 3 (h k) (h (k + 1)) (h (k + 2)) (by norm_num) (by norm_num)]; norm_num
  refine Real.injOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ ?_
  show Real.cos (T.angleAt k) = _
  rw [hc, Real.cos_pi_div_three]

theorem d0 : Erdos634.CertCoord.det3 0 0 3 0 (3 / 2) (3 * rt / 2) ≠ 0 := by have := rt_pos; unfold Erdos634.CertCoord.det3; nlinarith
theorem d1 : Erdos634.CertCoord.det3 6 0 (9 / 2) (3 * rt / 2) 3 0 ≠ 0 := by have := rt_pos; unfold Erdos634.CertCoord.det3; nlinarith
theorem d2 : Erdos634.CertCoord.det3 3 (3 * rt) (3 / 2) (3 * rt / 2) (9 / 2) (3 * rt / 2) ≠ 0 := by have := rt_pos; unfold Erdos634.CertCoord.det3; nlinarith
theorem d3 : Erdos634.CertCoord.det3 3 0 (9 / 2) (3 * rt / 2) (3 / 2) (3 * rt / 2) ≠ 0 := by have := rt_pos; unfold Erdos634.CertCoord.det3; nlinarith

/-- Corner tile at `(0,0)`; vertex 0 is the target corner. -/
noncomputable def U0 : Erdos634.Geometry.Tri := mkTri 0 0 3 0 (3 / 2) (3 * rt / 2) d0
/-- Corner tile at `(6,0)`. -/
noncomputable def U1 : Erdos634.Geometry.Tri := mkTri 6 0 (9 / 2) (3 * rt / 2) 3 0 d1
/-- Corner tile at the apex `(3, 3 sqrt 3)`. -/
noncomputable def U2 : Erdos634.Geometry.Tri := mkTri 3 (3 * rt) (3 / 2) (3 * rt / 2) (9 / 2) (3 * rt / 2) d2
/-- Central tile. -/
noncomputable def U3 : Erdos634.Geometry.Tri := mkTri 3 0 (9 / 2) (3 * rt / 2) (3 / 2) (3 * rt / 2) d3

theorem sides0 : ∀ k, U0.oppLen k = 3 := by
  have hr := rt_pos
  intro k; fin_cases k
  · exact dsq _ _ _ _ _ (by norm_num) (by first | linear_combination (9 / 4) * rt_sq | norm_num)
  · exact dsq _ _ _ _ _ (by norm_num) (by first | linear_combination (9 / 4) * rt_sq | norm_num)
  · exact dsq _ _ _ _ _ (by norm_num) (by first | linear_combination (9 / 4) * rt_sq | norm_num)
theorem sides1 : ∀ k, U1.oppLen k = 3 := by
  have hr := rt_pos
  intro k; fin_cases k
  · exact dsq _ _ _ _ _ (by norm_num) (by first | linear_combination (9 / 4) * rt_sq | norm_num)
  · exact dsq _ _ _ _ _ (by norm_num) (by first | linear_combination (9 / 4) * rt_sq | norm_num)
  · exact dsq _ _ _ _ _ (by norm_num) (by first | linear_combination (9 / 4) * rt_sq | norm_num)
theorem sides2 : ∀ k, U2.oppLen k = 3 := by
  have hr := rt_pos
  intro k; fin_cases k
  · exact dsq _ _ _ _ _ (by norm_num) (by first | linear_combination (9 / 4) * rt_sq | norm_num)
  · exact dsq _ _ _ _ _ (by norm_num) (by first | linear_combination (9 / 4) * rt_sq | norm_num)
  · exact dsq _ _ _ _ _ (by norm_num) (by first | linear_combination (9 / 4) * rt_sq | norm_num)
theorem sides3 : ∀ k, U3.oppLen k = 3 := by
  have hr := rt_pos
  intro k; fin_cases k
  · exact dsq _ _ _ _ _ (by norm_num) (by first | linear_combination (9 / 4) * rt_sq | norm_num)
  · exact dsq _ _ _ _ _ (by norm_num) (by first | linear_combination (9 / 4) * rt_sq | norm_num)
  · exact dsq _ _ _ _ _ (by norm_num) (by first | linear_combination (9 / 4) * rt_sq | norm_num)

theorem ang0 (k : Fin 3) : U0.angleAt k = Real.pi / 3 := ang_eq3 U0 (sides0 0) (sides0 1) (sides0 2) k
theorem ang1 (k : Fin 3) : U1.angleAt k = Real.pi / 3 := ang_eq3 U1 (sides1 0) (sides1 1) (sides1 2) k
theorem ang2 (k : Fin 3) : U2.angleAt k = Real.pi / 3 := ang_eq3 U2 (sides2 0) (sides2 1) (sides2 2) k
theorem ang3 (k : Fin 3) : U3.angleAt k = Real.pi / 3 := ang_eq3 U3 (sides3 0) (sides3 1) (sides3 2) k

/-! Points. -/
noncomputable abbrev q0 : Plane := mkPt 0 0
noncomputable abbrev q1 : Plane := mkPt 6 0
noncomputable abbrev q2 : Plane := mkPt 3 (3 * rt)
noncomputable abbrev qA : Plane := mkPt 3 0
noncomputable abbrev qB : Plane := mkPt (9 / 2) (3 * rt / 2)
noncomputable abbrev qC : Plane := mkPt (3 / 2) (3 * rt / 2)
noncomputable abbrev qX : Plane := mkPt 3 (3 * rt / 2)

theorem hA : qA = (1 - (1 / 2 : ℝ)) • q0 + (1 / 2 : ℝ) • q1 := by
  ext i; fin_cases i <;> simp [mkPt_zero, mkPt_one] <;> norm_num
theorem hC : qC = (1 - (1 / 2 : ℝ)) • q0 + (1 / 2 : ℝ) • q2 := by
  ext i; fin_cases i <;> simp [mkPt_zero, mkPt_one] <;> ring
theorem hB : qB = (1 - (1 / 2 : ℝ)) • q2 + (1 / 2 : ℝ) • q1 := by
  ext i; fin_cases i <;> simp [mkPt_zero, mkPt_one] <;> ring
theorem hX1 : qX = (1 - (1 / 2 : ℝ)) • qC + (1 / 2 : ℝ) • qB := by
  ext i; fin_cases i <;> simp [mkPt_zero, mkPt_one] <;> ring

theorem carr0 : U0.carrier = convexHull ℝ ({q0, qA, qC} : Set Plane) := carrier_mk _ _ _ _ _ _ _
theorem carr1 : U1.carrier = convexHull ℝ ({q1, qB, qA} : Set Plane) := carrier_mk _ _ _ _ _ _ _
theorem carr2 : U2.carrier = convexHull ℝ ({q2, qC, qB} : Set Plane) := carrier_mk _ _ _ _ _ _ _
theorem carr3 : U3.carrier = convexHull ℝ ({qA, qB, qC} : Set Plane) := carrier_mk _ _ _ _ _ _ _
theorem carrE' : EqT.carrier = convexHull ℝ ({q0, q1, q2} : Set Plane) := carrier_mk _ _ _ _ _ _ _

theorem mem_hull3 (a b c : Plane) : a ∈ convexHull ℝ ({a, b, c} : Set Plane) ∧ b ∈ convexHull ℝ ({a, b, c} : Set Plane) ∧
    c ∈ convexHull ℝ ({a, b, c} : Set Plane) :=
  ⟨subset_convexHull ℝ _ (by simp), subset_convexHull ℝ _ (by simp), subset_convexHull ℝ _ (by simp)⟩

theorem hull_sub (S T : Set Plane) (h : S ⊆ convexHull ℝ T) : convexHull ℝ S ⊆ convexHull ℝ T :=
  convexHull_min h (convex_convexHull ℝ T)

theorem seg_mem {a b E : Plane} {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hE : E = (1 - t) • a + t • b) (P : Set Plane)
    (ha : a ∈ convexHull ℝ P) (hb : b ∈ convexHull ℝ P) : E ∈ convexHull ℝ P := by
  subst hE
  exact (convex_convexHull ℝ P) ha hb (by linarith) h0 (by ring)

theorem sub3 (a b c : Plane) (P : Set Plane) (ha : a ∈ convexHull ℝ P) (hb : b ∈ convexHull ℝ P) (hc : c ∈ convexHull ℝ P) :
    convexHull ℝ ({a, b, c} : Set Plane) ⊆ convexHull ℝ P :=
  hull_sub _ _ (by
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl <;> assumption)

theorem hX2 : qX = (1 - (1 / 2 : ℝ)) • qA + (1 / 2 : ℝ) • q2 := by
  ext i; fin_cases i <;> simp [mkPt_zero, mkPt_one] <;> ring

theorem cover : U0.carrier ∪ U1.carrier ∪ U2.carrier ∪ U3.carrier = EqT.carrier := by
  rw [carr0, carr1, carr2, carr3, carrE']
  have hB' : ∀ T : Set Plane, True := fun _ => trivial
  apply Set.Subset.antisymm
  · intro x hx
    simp only [Set.mem_union] at hx
    have hsub : ∀ (T : Set Plane), T ⊆ convexHull ℝ ({q0, q1, q2} : Set Plane) →
        convexHull ℝ T ⊆ convexHull ℝ ({q0, q1, q2} : Set Plane) := fun T h => hull_sub T _ h
    have m := mem_hull3 q0 q1 q2
    have mA : qA ∈ convexHull ℝ ({q0, q1, q2} : Set Plane) := seg_mem (by norm_num) (by norm_num) hA _ m.1 m.2.1
    have mC : qC ∈ convexHull ℝ ({q0, q1, q2} : Set Plane) := seg_mem (by norm_num) (by norm_num) hC _ m.1 m.2.2
    have mB : qB ∈ convexHull ℝ ({q0, q1, q2} : Set Plane) := seg_mem (by norm_num) (by norm_num) hB _ m.2.2 m.2.1
    rcases hx with ((h | h) | h) | h
    · exact sub3 q0 qA qC _ m.1 mA mC h
    · exact sub3 q1 qB qA _ m.2.1 mB mA h
    · exact sub3 q2 qC qB _ m.2.2 mC mB h
    · exact sub3 qA qB qC _ mA mB mC h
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
    have m3 := mem_hull3 qA qB qC
    have m2 := mem_hull3 q2 qC qB
    have mX3 : qX ∈ convexHull ℝ ({qA, qB, qC} : Set Plane) := seg_mem (by norm_num) (by norm_num) hX1 _ m3.2.2 m3.2.1
    have mX2 : qX ∈ convexHull ℝ ({q2, qC, qB} : Set Plane) := seg_mem (by norm_num) (by norm_num) hX1 _ m2.2.1 m2.2.2
    have Q1sub : ∀ x, x ∈ convexHull ℝ ({qA, qC, q2} : Set Plane) →
        x ∈ convexHull ℝ ({q2, qC, qB} : Set Plane) ∨ x ∈ convexHull ℝ ({qA, qB, qC} : Set Plane) := by
      intro x hx
      rw [← c5] at hx
      rcases hx with h | h
      · right; exact sub3 qA qC qX _ m3.1 m3.2.2 mX3 h
      · left; exact sub3 qX qC q2 _ mX2 m2.2.1 m2.1 h
    have Q2sub : ∀ x, x ∈ convexHull ℝ ({qA, qB, q2} : Set Plane) →
        x ∈ convexHull ℝ ({q2, qC, qB} : Set Plane) ∨ x ∈ convexHull ℝ ({qA, qB, qC} : Set Plane) := by
      intro x hx
      rw [← c6] at hx
      rcases hx with h | h
      · right; exact sub3 qA qB qX _ m3.1 m3.2.1 mX3 h
      · left; exact sub3 qX qB q2 _ mX2 m2.2.2 m2.1 h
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


theorem sepV (f : Plane →ᵃ[ℝ] ℝ) (hf : f.linear ≠ 0) (P Q : Set Plane)
    (h : ((∀ x ∈ P, f x ≤ 0) ∧ (∀ x ∈ Q, 0 ≤ f x)) ∨ ((∀ x ∈ Q, f x ≤ 0) ∧ (∀ x ∈ P, 0 ≤ f x))) :
    Disjoint (interior (convexHull ℝ P)) (interior (convexHull ℝ Q)) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact interiors_disjoint_of_cut f hf (Erdos634.Draft.BeesonMap30a.hull_le_zero P f h1) (hull_subset_halfplane Q f h2)
  · exact (interiors_disjoint_of_cut f hf (Erdos634.Draft.BeesonMap30a.hull_le_zero Q f h1) (hull_subset_halfplane P f h2)).symm

noncomputable abbrev fAC : Plane →ᵃ[ℝ] ℝ := lineFun 3 0 (3 / 2) (3 * rt / 2)
noncomputable abbrev fAB : Plane →ᵃ[ℝ] ℝ := lineFun 3 0 (9 / 2) (3 * rt / 2)
noncomputable abbrev fCB : Plane →ᵃ[ℝ] ℝ := lineFun (3 / 2) (3 * rt / 2) (9 / 2) (3 * rt / 2)
noncomputable abbrev fX3 : Plane →ᵃ[ℝ] ℝ := lineFun 3 0 3 (3 * rt)

theorem fAC_ne : fAC.linear ≠ 0 := lineFun_linear_ne_zero (Or.inl (by norm_num))
theorem fAB_ne : fAB.linear ≠ 0 := lineFun_linear_ne_zero (Or.inl (by norm_num))
theorem fCB_ne : fCB.linear ≠ 0 := lineFun_linear_ne_zero (Or.inl (by norm_num))
theorem fX3_ne : fX3.linear ≠ 0 := lineFun_linear_ne_zero (Or.inr (by have := rt_pos; intro h; linarith))

theorem dis03 : Disjoint (interior U0.carrier) (interior U3.carrier) := by
  rw [carr0, carr3]; refine sepV fAC fAC_ne _ _ ?_
  exact Or.inr ⟨(by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx; rcases hx with rfl | rfl | rfl <;> simp [lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [rt_pos, rt_sq]), (by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx; rcases hx with rfl | rfl | rfl <;> simp [lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [rt_pos, rt_sq])⟩
theorem dis02 : Disjoint (interior U0.carrier) (interior U2.carrier) := by
  rw [carr0, carr2]; refine sepV fAC fAC_ne _ _ ?_
  exact Or.inr ⟨(by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx; rcases hx with rfl | rfl | rfl <;> simp [lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [rt_pos, rt_sq]), (by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx; rcases hx with rfl | rfl | rfl <;> simp [lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [rt_pos, rt_sq])⟩
theorem dis13 : Disjoint (interior U1.carrier) (interior U3.carrier) := by
  rw [carr1, carr3]; refine sepV fAB fAB_ne _ _ ?_
  first | exact Or.inl ⟨(by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx; rcases hx with rfl | rfl | rfl <;> simp [lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [rt_pos, rt_sq]), (by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx; rcases hx with rfl | rfl | rfl <;> simp [lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [rt_pos, rt_sq])⟩
theorem dis12 : Disjoint (interior U1.carrier) (interior U2.carrier) := by
  rw [carr1, carr2]; refine sepV fAB fAB_ne _ _ ?_
  first | exact Or.inl ⟨(by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx; rcases hx with rfl | rfl | rfl <;> simp [lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [rt_pos, rt_sq]), (by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx; rcases hx with rfl | rfl | rfl <;> simp [lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [rt_pos, rt_sq])⟩
theorem dis23 : Disjoint (interior U2.carrier) (interior U3.carrier) := by
  rw [carr2, carr3]; refine sepV fCB fCB_ne _ _ ?_
  exact Or.inr ⟨(by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx; rcases hx with rfl | rfl | rfl <;> simp [lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [rt_pos, rt_sq]), (by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx; rcases hx with rfl | rfl | rfl <;> simp [lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [rt_pos, rt_sq])⟩
theorem dis01 : Disjoint (interior U0.carrier) (interior U1.carrier) := by
  rw [carr0, carr1]; refine sepV fX3 fX3_ne _ _ ?_
  exact Or.inr ⟨(by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx; rcases hx with rfl | rfl | rfl <;> simp [lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [rt_pos, rt_sq]), (by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx; rcases hx with rfl | rfl | rfl <;> simp [lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [rt_pos, rt_sq])⟩

/-- **The witness.**  A `SimRD 4` of `EqT` by the four equilateral tiles of side 3; model `U0`. -/
noncomputable def D4 : SimRD 4 where
  region := EqT.carrier
  tile := ![U0, U1, U2, U3]
  covers := by
    rw [← cover]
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
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact dis01 | exact dis01.symm | exact dis02 | exact dis02.symm | exact dis03 | exact dis03.symm | exact dis12 | exact dis12.symm | exact dis13 | exact dis13.symm | exact dis23 | exact dis23.symm
  model := U0
  angles_match := by
    intro i
    refine ⟨Equiv.refl _, fun v => ?_⟩
    fin_cases i <;> simp [ang0, ang1, ang2, ang3]

theorem thm54_witness4 :
    ∃ l : Fin 3, D4.model.angleAt l = Real.pi / 3 ∨ D4.model.angleAt l = 2 * Real.pi / 3 :=
  Erdos634.Draft.LaczFormal.T51i5.thm54_similar D4 EqT rfl eq_angle

theorem hrat4 : ∀ l, ∃ q : ℚ, D4.model.angleAt l = q * Real.pi := fun l =>
  ⟨1 / 3, by show U0.angleAt l = _; rw [ang0]; push_cast; ring⟩

theorem thm51_printed_D4 :
    ∃ σ ρ : Equiv.Perm (Fin 3), Erdos634.Draft.LaczFormal.T51p.Out51p (D4.model.angleAt (σ 0)) (D4.model.angleAt (σ 1))
      (D4.model.angleAt (σ 2)) (EqT.angleAt (ρ 0)) (EqT.angleAt (ρ 1)) (EqT.angleAt (ρ 2)) :=
  Erdos634.Draft.LaczFormal.T51p.thm51_similar_printed D4 EqT rfl hrat4

theorem mkPt_eq_iff {a b c d : ℝ} : mkPt a b = mkPt c d ↔ a = c ∧ b = d :=
  ⟨fun h => ⟨by simpa using congrArg (fun v : Plane => v 0) h, by simpa using congrArg (fun v : Plane => v 1) h⟩,
   fun h => by rw [h.1, h.2]⟩

/-- The labelling of tile corners by model corners: the identity on every tile. -/
def idx4 : Fin 4 → Equiv.Perm (Fin 3) := fun _ => Equiv.refl _

theorem scnt_eq (P : Plane) (l : Fin 3) (S : Finset (Fin 4 × Fin 3))
    (h : ∀ i v, ((D4.tile i).pts v = P ∧ idx4 i v = l) ↔ (i, v) ∈ S) : scnt D4 idx4 P l = S.card := by
  unfold scnt; congr 1; ext ⟨i, v⟩; simp [h]

/-- The corner counts of the real dissection `D4` at the three corners of `EqT`: one tile corner of model type 0 at each corner, none of type 1 or 2. -/
theorem scnt_corner (i l : Fin 3) : scnt D4 idx4 (EqT.pts i) l = if l = 0 then 1 else 0 := by
  have hr : rt ≠ 0 := rt_pos.ne'
  have hEq : EqT.pts = ![q0, q1, q2] := Erdos634.CertCoord.mkTri_pts _ _ _ _ _ _ _
  rw [hEq]
  have key : ∀ (P : Plane) (l : Fin 3) (S : Finset (Fin 4 × Fin 3)),
      (∀ i v, ((D4.tile i).pts v = P ∧ idx4 i v = l) ↔ (i, v) ∈ S) → scnt D4 idx4 P l = S.card := fun P l S h => scnt_eq P l S h
  fin_cases i <;> fin_cases l
  · rw [key _ _ {(0, 0)} ?_]
    · simp
    intro i v; fin_cases i <;> fin_cases v <;> simp [D4, idx4, U0, U1, U2, U3, mkPt_eq_iff, hr] <;> norm_num
  · rw [key _ _ ∅ ?_]
    · simp
    intro i v; fin_cases i <;> fin_cases v <;> simp [D4, idx4, U0, U1, U2, U3, mkPt_eq_iff, hr] <;> norm_num
  · rw [key _ _ ∅ ?_]
    · simp
    intro i v; fin_cases i <;> fin_cases v <;> simp [D4, idx4, U0, U1, U2, U3, mkPt_eq_iff, hr] <;> norm_num
  · rw [key _ _ {(1, 0)} ?_]
    · simp
    intro i v; fin_cases i <;> fin_cases v <;> simp [D4, idx4, U0, U1, U2, U3, mkPt_eq_iff, hr] <;> norm_num
  · rw [key _ _ ∅ ?_]
    · simp
    intro i v; fin_cases i <;> fin_cases v <;> simp [D4, idx4, U0, U1, U2, U3, mkPt_eq_iff, hr] <;> norm_num
  · rw [key _ _ ∅ ?_]
    · simp
    intro i v; fin_cases i <;> fin_cases v <;> simp [D4, idx4, U0, U1, U2, U3, mkPt_eq_iff, hr] <;> norm_num
  · rw [key _ _ {(2, 0)} ?_]
    · simp
    intro i v; fin_cases i <;> fin_cases v <;> simp [D4, idx4, U0, U1, U2, U3, mkPt_eq_iff, hr] <;> norm_num
  · rw [key _ _ ∅ ?_]
    · simp
    intro i v; fin_cases i <;> fin_cases v <;> simp [D4, idx4, U0, U1, U2, U3, mkPt_eq_iff, hr] <;> norm_num
  · rw [key _ _ ∅ ?_]
    · simp
    intro i v; fin_cases i <;> fin_cases v <;> simp [D4, idx4, U0, U1, U2, U3, mkPt_eq_iff, hr] <;> norm_num

theorem scnt_sum0 : (∑ i : Fin 3, scnt D4 idx4 (EqT.pts i) 0) = 3 := by simp [scnt_corner, Fin.sum_univ_three]
theorem scnt_sum1 : (∑ i : Fin 3, scnt D4 idx4 (EqT.pts i) 1) = 0 := by simp [scnt_corner, Fin.sum_univ_three]

/-- **Geometric case (3,0).**  `T51n.case30` with the corner counts `c i l = scnt D4 idx4 (EqT.pts i) l` READ OFF the real dissection `D4`
(not supplied as free arithmetic data): the hypotheses on `c` (`c i 2 = 0`, row sums, totals `(3,0)`) are consequences of the geometry.
Still vacuous / arithmetic: the hypothesis `hconj` (`ConjTile 3 1 1 1 3 0`, proved arithmetically by `W4.conjTile_333`), and the link between `scnt` and `hAe`
(here `hAe` is checked directly from the counts and the angles, as `case30` requires). -/
theorem case30_geo :
    ∃ σ : Equiv.Perm (Fin 3), Erdos634.Draft.LaczFormal4.T51d.Out51x (D4.model.angleAt (σ 0)) (D4.model.angleAt (σ 1)) (D4.model.angleAt (σ 2))
      (EqT.angleAt 0) (EqT.angleAt 1) (EqT.angleAt 2) := by
  have hm : ∀ l, D4.model.angleAt l = Real.pi / 3 := fun l => ang0 l
  exact Erdos634.Draft.LaczFormal4.T51d.case30 (n := 3) (by norm_num) (fun l => D4.model.angleAt l) (fun i => EqT.angleAt i)
    (fun i l => scnt D4 idx4 (EqT.pts i) l) (fun _ => 1)
    (by intro l; simp [hm]) 0 1 2 (by decide) (by decide) (by decide)
    (by intro i; simp [scnt_corner]) (by intro i; simp [scnt_corner])
    (by intro i; simp [scnt_corner, hm, eq_angle])
    (by simp [hm]; ring) (by intro l; simp) (by simp)
    (by simp [scnt_sum0, scnt_sum1]) ⟨scnt_sum0, scnt_sum1⟩
    (V := fun _ => False) (by rw [scnt_sum0, scnt_sum1]; simpa using Erdos634.Draft.LaczFormal.W4.conjTile_333)

end Erdos634.Draft.LaczFormal.W5

#print axioms Erdos634.Draft.LaczFormal.W5.thm54_witness4
#print axioms Erdos634.Draft.LaczFormal.W5.thm51_printed_D4
#print axioms Erdos634.Draft.LaczFormal.W5.scnt_corner
#print axioms Erdos634.Draft.LaczFormal.W5.case30_geo
