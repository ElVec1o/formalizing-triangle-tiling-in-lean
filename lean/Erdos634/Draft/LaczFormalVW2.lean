-- Draft/LaczFormalVW2.lean -- WITNESS for Laczkovich, Discrete Math. 140 (1995), Theorem 5.4, the 2 pi/3 branch.
--   The equilateral triangle `EqT` (side 6) is cut at its centroid G = (3, sqrt 3) into THREE congruent (30,30,120) tiles
--   (P0 P1 G), (P1 P2 G), (P2 P0 G).  `T51i5.thm54_similar` is applied (region = carrier of `EqT`, all angles pi/3 : hypotheses proved);
--   the model has angles (pi/6, pi/6, 2 pi/3), so NO model angle is pi/3 and the conclusion is carried by the 2 pi/3 disjunct (`vw_thm54_branch`).
-- NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 5.4), Beeson-Zhang (SimRD, cevian gluing).
import Erdos634.Draft.LaczFormalDM140W1

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.CertCoord Erdos634.CertGeom Erdos634.GlueCut
open Erdos634.Draft.SumTwoSquares Erdos634.Draft.LaczFormal.RG Erdos634.Draft.LaczFormal.T51j4 Erdos634.Draft.LaczFormal.W1

namespace Erdos634.Draft.LaczFormal.VW2

noncomputable abbrev P0 : Plane := mkPt 0 0
noncomputable abbrev P1 : Plane := mkPt 6 0
noncomputable abbrev P2 : Plane := mkPt 3 (3 * rt)
noncomputable abbrev G : Plane := mkPt 3 rt
noncomputable abbrev K : Plane := mkPt (3 / 2) (3 * rt / 2)

theorem d0 : Erdos634.CertCoord.det3 0 0 6 0 3 rt ≠ 0 := by have := rt_pos; unfold Erdos634.CertCoord.det3; nlinarith
theorem d1 : Erdos634.CertCoord.det3 6 0 3 (3 * rt) 3 rt ≠ 0 := by have := rt_pos; unfold Erdos634.CertCoord.det3; nlinarith
theorem d2 : Erdos634.CertCoord.det3 3 (3 * rt) 0 0 3 rt ≠ 0 := by have := rt_pos; unfold Erdos634.CertCoord.det3; nlinarith

noncomputable def S0 : Erdos634.Geometry.Tri := mkTri 0 0 6 0 3 rt d0
noncomputable def S1 : Erdos634.Geometry.Tri := mkTri 6 0 3 (3 * rt) 3 rt d1
noncomputable def S2 : Erdos634.Geometry.Tri := mkTri 3 (3 * rt) 0 0 3 rt d2

theorem rp : 0 ≤ 2 * rt := by have := rt_pos; linarith

theorem s0_0 : S0.oppLen 0 = 2 * rt := dsq _ _ _ _ _ rp (by nlinarith [rt_sq])
theorem s0_1 : S0.oppLen 1 = 2 * rt := dsq _ _ _ _ _ rp (by nlinarith [rt_sq])
theorem s0_2 : S0.oppLen 2 = 6 := dsq _ _ _ _ _ (by norm_num) (by norm_num)
theorem s1_0 : S1.oppLen 0 = 2 * rt := dsq _ _ _ _ _ rp (by nlinarith [rt_sq])
theorem s1_1 : S1.oppLen 1 = 2 * rt := dsq _ _ _ _ _ rp (by nlinarith [rt_sq])
theorem s1_2 : S1.oppLen 2 = 6 := dsq _ _ _ _ _ (by norm_num) (by nlinarith [rt_sq])
theorem s2_0 : S2.oppLen 0 = 2 * rt := dsq _ _ _ _ _ rp (by nlinarith [rt_sq])
theorem s2_1 : S2.oppLen 1 = 2 * rt := dsq _ _ _ _ _ rp (by nlinarith [rt_sq])
theorem s2_2 : S2.oppLen 2 = 6 := dsq _ _ _ _ _ (by norm_num) (by nlinarith [rt_sq])

/-- A triangle with sides (2 sqrt 3, 2 sqrt 3, 6) has angles (pi/6, pi/6, 2 pi/3). -/
theorem ang_120 (T : Erdos634.Geometry.Tri) (h0 : T.oppLen 0 = 2 * rt) (h1 : T.oppLen 1 = 2 * rt) (h2 : T.oppLen 2 = 6) :
    T.angleAt 0 = Real.pi / 6 ∧ T.angleAt 1 = Real.pi / 6 ∧ T.angleAt 2 = 2 * Real.pi / 3 := by
  have hr := rt_pos
  have hs := rt_sq
  have hpi := Real.pi_pos
  have rng : ∀ k : Fin 3, 0 ≤ T.angleAt k ∧ T.angleAt k ≤ Real.pi := fun k =>
    ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
  refine ⟨?_, ?_, ?_⟩
  · have hc : Real.cos (T.angleAt 0) = rt / 2 := by
      rw [cos_core T 0 (2 * rt) _ _ h0 (by show T.oppLen 1 = _; exact h1) (by show T.oppLen 2 = _; exact h2) (by positivity) (by norm_num),
        div_eq_iff (by positivity)]
      nlinarith
    refine Real.injOn_cos (rng 0) ⟨by positivity, by linarith⟩ ?_
    rw [hc, Real.cos_pi_div_six]; rfl
  · have hc : Real.cos (T.angleAt 1) = rt / 2 := by
      rw [cos_core T 1 (2 * rt) 6 (2 * rt) h1 (by show T.oppLen 2 = _; exact h2) (by show T.oppLen 0 = _; exact h0) (by norm_num) (by positivity),
        div_eq_iff (by positivity)]
      nlinarith
    refine Real.injOn_cos (rng 1) ⟨by positivity, by linarith⟩ ?_
    rw [hc, Real.cos_pi_div_six]; rfl
  · have hc : Real.cos (T.angleAt 2) = -(1 / 2) := by
      rw [cos_core T 2 6 (2 * rt) (2 * rt) h2 (by show T.oppLen 0 = _; exact h0) (by show T.oppLen 1 = _; exact h1) (by positivity) (by positivity),
        div_eq_iff (by positivity)]
      nlinarith
    refine Real.injOn_cos (rng 2) ⟨by positivity, by linarith⟩ ?_
    rw [hc, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]

/-! cut geometry -/

theorem hK : K = (1 - (1 / 2 : ℝ)) • P0 + (1 / 2 : ℝ) • P2 := by
  ext i; fin_cases i <;> simp [mkPt_zero, mkPt_one] <;> ring
theorem hGK : G = (1 - (1 / 3 : ℝ)) • K + (1 / 3 : ℝ) • P1 := by
  ext i; fin_cases i <;> simp [mkPt_zero, mkPt_one] <;> ring
theorem hKp : K = (1 - (1 / 2 : ℝ)) • P2 + (1 / 2 : ℝ) • P0 := by
  ext i; fin_cases i <;> simp [mkPt_zero, mkPt_one] <;> ring

abbrev H (a b c : Plane) : Set Plane := convexHull ℝ ({a, b, c} : Set Plane)

theorem hp (a b c d e f : Plane) (h : ∀ x, (x = a ∨ x = b ∨ x = c) ↔ (x = d ∨ x = e ∨ x = f)) : H a b c = H d e f := by
  unfold H; rw [hullperm a b c d e f h]

theorem f1 : H P0 P1 K ∪ H K P1 P2 = H P0 P1 P2 :=
  Erdos634.Draft.BeesonMap30a.cevian_union (by norm_num) (by norm_num) hK
theorem f2 : H K P2 G ∪ H G P2 P1 = H K P2 P1 :=
  Erdos634.Draft.BeesonMap30a.cevian_union (by norm_num) (by norm_num) hGK
theorem f3 : H K P0 G ∪ H G P0 P1 = H K P0 P1 :=
  Erdos634.Draft.BeesonMap30a.cevian_union (by norm_num) (by norm_num) hGK
theorem f4 : H P2 G K ∪ H K G P0 = H P2 G P0 :=
  Erdos634.Draft.BeesonMap30a.cevian_union (by norm_num) (by norm_num) hKp

theorem carr0 : S0.carrier = H P0 P1 G := carrier_mk _ _ _ _ _ _ _
theorem carr1 : S1.carrier = H P1 P2 G := carrier_mk _ _ _ _ _ _ _
theorem carr2 : S2.carrier = H P2 P0 G := carrier_mk _ _ _ _ _ _ _

theorem cover3 : S0.carrier ∪ S1.carrier ∪ S2.carrier = EqT.carrier := by
  have e5 : EqT.carrier = H P0 P1 P2 := carrE
  have p1 := hp K P1 P2 K P2 P1 (fun x => by tauto)
  have p2 := hp P0 P1 K K P0 P1 (fun x => by tauto)
  have p3 := hp P2 G K K P2 G (fun x => by tauto)
  have p4 := hp K G P0 K P0 G (fun x => by tauto)
  have p5 := hp P0 P1 G G P0 P1 (fun x => by tauto)
  have p6 := hp P1 P2 G G P2 P1 (fun x => by tauto)
  have p7 := hp P2 P0 G P2 G P0 (fun x => by tauto)
  rw [carr0, carr1, carr2, e5, p5, p6, p7, ← f4, p3, p4, ← f1, p1, ← f2, p2, ← f3]
  exact Set.ext fun x => by simp only [Set.mem_union]; tauto

/-- line P1 G : S1 on the `<= 0` side, S0 on the `>= 0` side; line G P2 : S1 `<= 0`, S2 `>= 0`; line G P0 : S2 `<= 0`, S0 `>= 0`. -/
noncomputable abbrev l1 : Plane →ᵃ[ℝ] ℝ := lineFun 6 0 3 rt
noncomputable abbrev l2 : Plane →ᵃ[ℝ] ℝ := lineFun 3 rt 3 (3 * rt)
noncomputable abbrev l3 : Plane →ᵃ[ℝ] ℝ := lineFun 3 rt 0 0

theorem l1_ne : l1.linear ≠ 0 := lineFun_linear_ne_zero (Or.inl (by norm_num))
theorem l2_ne : l2.linear ≠ 0 := lineFun_linear_ne_zero (Or.inr (by have := rt_pos; intro h; linarith))
theorem l3_ne : l3.linear ≠ 0 := lineFun_linear_ne_zero (Or.inl (by norm_num))

theorem disj10 : Disjoint (interior S1.carrier) (interior S0.carrier) := by
  have hr := rt_pos
  refine interiors_disjoint_of_cut l1 l1_ne ?_ ?_
  · rw [carr1]; apply Erdos634.Draft.BeesonMap30a.hull_le_zero
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> simp [lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith
  · rw [carr0]; apply hull_subset_halfplane
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> simp [lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith

theorem disj12 : Disjoint (interior S1.carrier) (interior S2.carrier) := by
  have hr := rt_pos
  refine interiors_disjoint_of_cut l2 l2_ne ?_ ?_
  · rw [carr1]; apply Erdos634.Draft.BeesonMap30a.hull_le_zero
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> simp [lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith
  · rw [carr2]; apply hull_subset_halfplane
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> simp [lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith

theorem disj20 : Disjoint (interior S2.carrier) (interior S0.carrier) := by
  have hr := rt_pos
  refine interiors_disjoint_of_cut l3 l3_ne ?_ ?_
  · rw [carr2]; apply Erdos634.Draft.BeesonMap30a.hull_le_zero
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> simp [lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith
  · rw [carr0]; apply hull_subset_halfplane
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> simp [lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith

/-- **The witness**: `SimRD 3` of `EqT` by three congruent (30,30,120) tiles. -/
noncomputable def D120 : SimRD 3 where
  region := EqT.carrier
  tile := ![S0, S1, S2]
  covers := by
    rw [← cover3]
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
    · exact disj10.symm
    · exact disj20.symm
    · exact disj10
    · exact absurd rfl hij
    · exact disj12
    · exact disj20
    · exact disj12.symm
    · exact absurd rfl hij
  model := S0
  angles_match := by
    intro i
    refine ⟨Equiv.refl _, fun v => ?_⟩
    obtain ⟨a0, a1, a2⟩ := ang_120 S0 s0_0 s0_1 s0_2
    fin_cases i
    · rfl
    · obtain ⟨b0, b1, b2⟩ := ang_120 S1 s1_0 s1_1 s1_2
      fin_cases v
      · show S0.angleAt 0 = S1.angleAt 0; rw [a0, b0]
      · show S0.angleAt 1 = S1.angleAt 1; rw [a1, b1]
      · show S0.angleAt 2 = S1.angleAt 2; rw [a2, b2]
    · obtain ⟨b0, b1, b2⟩ := ang_120 S2 s2_0 s2_1 s2_2
      fin_cases v
      · show S0.angleAt 0 = S2.angleAt 0; rw [a0, b0]
      · show S0.angleAt 1 = S2.angleAt 1; rw [a1, b1]
      · show S0.angleAt 2 = S2.angleAt 2; rw [a2, b2]

/-- **Theorem 5.4 (Laczkovich 1995) on the (30,30,120) centroid dissection**; the pi/3 disjunct is FALSE for this model, so the 2 pi/3 disjunct holds. -/
theorem vw_thm54_branch :
    (∃ l : Fin 3, D120.model.angleAt l = Real.pi / 3 ∨ D120.model.angleAt l = 2 * Real.pi / 3) ∧
    (¬ ∃ l : Fin 3, D120.model.angleAt l = Real.pi / 3) ∧ D120.model.angleAt 2 = 2 * Real.pi / 3 := by
  have hpi := Real.pi_pos
  obtain ⟨a0, a1, a2⟩ := ang_120 S0 s0_0 s0_1 s0_2
  refine ⟨Erdos634.Draft.LaczFormal.T51i5.thm54_similar D120 EqT rfl eq_angle, ?_, a2⟩
  rintro ⟨l, hl⟩
  have key : ∀ l : Fin 3, S0.angleAt l = Real.pi / 6 ∨ S0.angleAt l = 2 * Real.pi / 3 := by
    intro l; fin_cases l
    exacts [Or.inl a0, Or.inl a1, Or.inr a2]
  have hl' : S0.angleAt l = Real.pi / 3 := hl
  rcases key l with h | h <;> linarith

end Erdos634.Draft.LaczFormal.VW2

#print axioms Erdos634.Draft.LaczFormal.VW2.vw_thm54_branch
