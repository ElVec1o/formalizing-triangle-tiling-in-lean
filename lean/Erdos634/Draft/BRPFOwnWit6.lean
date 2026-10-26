import Mathlib
import Erdos634.Draft.BRPFF
import Erdos634.Draft.PrimeWitness2
import Erdos634.Draft.G3CAng

/-!
# BRPFOwnWit6: hypothesis witness for the leaf `iso2` (right-angled tile `(alpha, beta, pi/2)`, target `(beta, beta, 2 alpha)`), on a REAL 2-tile dissection

NOTE, UNAUDITED.  Credit: Beeson (arXiv 1206.1974, Thm 7.8), Beeson and Rosu (arXiv 2607.23453, Table 3 line 2, `N = 2`), Laczkovich, Bonfioli.
Formalization debt (non-vacuity of the own-route leaf hypotheses), not progress on the /goal outcomes.

The isosceles triangle `(0,4), (-3,0), (3,0)` (sides `5, 5, 6`) is cut by its altitude into two copies of the `3-4-5` right triangle (the construction of
`PrimeWitness2.exists_prime_dissection`, `RWGlue.glue_two`, with the coordinates `(0,4), (-3,0), (3,0)` instead of `(1,1), (0,0), (2,0)`).  Tile angles
`alpha` (`cos = 4/5`), `beta` (`cos = 3/5`), `pi/2`; target angles `beta, beta, 2 alpha` (`cos 2 alpha = 7/25`).  `N = 2`, so `Excl 2` is trivial: a
non-vacuity witness for the leaf's hypotheses, not an exclusion.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.RWGlue Erdos634.Draft.RWPieces Erdos634.Draft.RAAssemble Erdos634.Draft.TheoremPConditional
  Erdos634.Draft.LaczFormal Erdos634.Draft.G3CAng
open Erdos634.RouteOneCrossing (selfDissection)

namespace Erdos634.Draft.BRPFOwnWit6

theorem det_T : det3 0 4 (-3) 0 3 0 ≠ 0 := by unfold det3; norm_num
theorem det_T1 : det3 0 4 (-3) 0 0 0 ≠ 0 := by unfold det3; norm_num
theorem det_T2 : det3 0 4 0 0 3 0 ≠ 0 := by unfold det3; norm_num

noncomputable def T : Tri := mkTri 0 4 (-3) 0 3 0 det_T
noncomputable def T1 : Tri := mkTri 0 4 (-3) 0 0 0 det_T1
noncomputable def T2 : Tri := mkTri 0 4 0 0 3 0 det_T2

theorem T2_cong_T1 : T2.Congruent T1 := by
  have hs : dist (mkPt (0 : ℝ) 4) (mkPt 3 0) = dist (mkPt (0 : ℝ) 4) (mkPt (-3) 0) := by
    refine eq_of_sq_eq dist_nonneg dist_nonneg ?_
    rw [dist_sq_mkPt, dist_sq_mkPt]; norm_num
  have hone : dist (mkPt (3 : ℝ) 0) (mkPt 0 0) = dist (mkPt (-3 : ℝ) 0) (mkPt 0 0) := by
    refine eq_of_sq_eq dist_nonneg dist_nonneg ?_
    rw [dist_sq_mkPt, dist_sq_mkPt]; norm_num
  refine (T2.congruent_relabel (Equiv.swap (1 : Fin 3) 2)).trans ?_
  refine SssCongruent.congruent_of_dist_three ?_ ?_ ?_
  · show dist (mkPt (0 : ℝ) 4) (mkPt 3 0) = dist (mkPt (0 : ℝ) 4) (mkPt (-3) 0)
    exact hs
  · show dist (mkPt (3 : ℝ) 0) (mkPt 0 0) = dist (mkPt (-3 : ℝ) 0) (mkPt 0 0)
    exact hone
  · show dist (mkPt (0 : ℝ) 0) (mkPt 0 4) = dist (mkPt (0 : ℝ) 0) (mkPt 0 4)
    rfl

/-- the 2-tile dissection of `T` by `T1`, with target `T` and model `T1` kept -/
theorem exists_two : ∃ D : CongruentDissection 2, D.target = T ∧ D.model = T1 := by
  set D1 : CongruentDissection 1 :=
    { toDissection := selfDissection T1, model := T1, tiles_congruent := fun _ => Tri.Congruent.refl T1 }
  set D2 : CongruentDissection 1 :=
    { toDissection := selfDissection T2, model := T1, tiles_congruent := fun _ => T2_cong_T1 }
  have hlm : AffineMap.lineMap (mkPt (-3 : ℝ) 0) (mkPt 3 0) (1 / 2 : ℝ) = mkPt 0 0 := by
    rw [lm]; congr 1 <;> norm_num
  exact glue_two T T1 T2 (1 / 2) (by norm_num) (by norm_num)
    (by show mkPt (0 : ℝ) 4 = mkPt 0 4; rfl) (by show mkPt (-3 : ℝ) 0 = mkPt (-3) 0; rfl)
    (by show mkPt (0 : ℝ) 0 = AffineMap.lineMap (mkPt (-3 : ℝ) 0) (mkPt 3 0) (1 / 2); rw [hlm])
    (by show mkPt (0 : ℝ) 4 = mkPt 0 4; rfl) (by show mkPt (0 : ℝ) 0 = AffineMap.lineMap (mkPt (-3 : ℝ) 0) (mkPt 3 0) (1 / 2); rw [hlm])
    (by show mkPt (3 : ℝ) 0 = mkPt 3 0; rfl)
    D1 D2 (Tri.Congruent.refl _) (Tri.Congruent.refl _) (Tri.Congruent.refl _)

theorem dsq {x₁ y₁ x₂ y₂ c : ℝ} (hc : 0 < c) (h : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 = c ^ 2) :
    dist (mkPt x₁ y₁) (mkPt x₂ y₂) = c := by
  have h2 : dist (mkPt x₁ y₁) (mkPt x₂ y₂) ^ 2 = c ^ 2 := by rw [dist_sq_mkPt]; exact h
  have h3 : (dist (mkPt x₁ y₁) (mkPt x₂ y₂) - c) * (dist (mkPt x₁ y₁) (mkPt x₂ y₂) + c) = 0 := by
    linear_combination h2
  have := dist_nonneg (x := mkPt x₁ y₁) (y := mkPt x₂ y₂)
  rcases mul_eq_zero.mp h3 with h4 | h4
  · linarith
  · linarith

theorem T_opp : T.oppLen 0 = 6 ∧ T.oppLen 1 = 5 ∧ T.oppLen 2 = 5 :=
  ⟨dsq (x₁ := -3) (y₁ := 0) (x₂ := 3) (y₂ := 0) (by norm_num) (by norm_num),
   dsq (x₁ := 3) (y₁ := 0) (x₂ := 0) (y₂ := 4) (by norm_num) (by norm_num),
   dsq (x₁ := 0) (y₁ := 4) (x₂ := -3) (y₂ := 0) (by norm_num) (by norm_num)⟩

theorem T1_opp : T1.oppLen 0 = 3 ∧ T1.oppLen 1 = 4 ∧ T1.oppLen 2 = 5 :=
  ⟨dsq (x₁ := -3) (y₁ := 0) (x₂ := 0) (y₂ := 0) (by norm_num) (by norm_num),
   dsq (x₁ := 0) (y₁ := 0) (x₂ := 0) (y₂ := 4) (by norm_num) (by norm_num),
   dsq (x₁ := 0) (y₁ := 4) (x₂ := -3) (y₂ := 0) (by norm_num) (by norm_num)⟩

theorem T1_cos0 : Real.cos (T1.angleAt 0) = 4 / 5 := by
  have := cos_s0 T1 1 (by simp [T1_opp.2.1]) (by simp [T1_opp.2.2])
  simp only [Equiv.Perm.coe_one, id_eq] at this
  rw [this, T1_opp.1, T1_opp.2.1, T1_opp.2.2]; norm_num

theorem T1_cos1 : Real.cos (T1.angleAt 1) = 3 / 5 := by
  have := cos_s1 T1 1 (by simp [T1_opp.1]) (by simp [T1_opp.2.2])
  simp only [Equiv.Perm.coe_one, id_eq] at this
  rw [this, T1_opp.1, T1_opp.2.1, T1_opp.2.2]; norm_num

theorem T1_cos2 : Real.cos (T1.angleAt 2) = 0 := by
  have := cos_s2 T1 1 (by simp [T1_opp.1]) (by simp [T1_opp.2.1])
  simp only [Equiv.Perm.coe_one, id_eq] at this
  rw [this, T1_opp.1, T1_opp.2.1, T1_opp.2.2]; norm_num

theorem T_cos0 : Real.cos (T.angleAt 0) = 7 / 25 := by
  have := cos_s0 T 1 (by simp [T_opp.2.1]) (by simp [T_opp.2.2])
  simp only [Equiv.Perm.coe_one, id_eq] at this
  rw [this, T_opp.1, T_opp.2.1, T_opp.2.2]; norm_num

theorem T_cos1 : Real.cos (T.angleAt 1) = 3 / 5 := by
  have := cos_s1 T 1 (by simp [T_opp.1]) (by simp [T_opp.2.2])
  simp only [Equiv.Perm.coe_one, id_eq] at this
  rw [this, T_opp.1, T_opp.2.1, T_opp.2.2]; norm_num

theorem T_cos2 : Real.cos (T.angleAt 2) = 3 / 5 := by
  have := cos_s2 T 1 (by simp [T_opp.1]) (by simp [T_opp.2.1])
  simp only [Equiv.Perm.coe_one, id_eq] at this
  rw [this, T_opp.1, T_opp.2.1, T_opp.2.2]; norm_num

theorem angle_mem' (T : Tri) (k : Fin 3) : 0 ≤ T.angleAt k ∧ T.angleAt k ≤ Real.pi :=
  Erdos634.Draft.FluxPaperWitness.cornerAngle_mem' _ _ _

theorem T1_angle2 : T1.angleAt 2 = Real.pi / 2 :=
  Real.injOn_cos (Erdos634.Draft.FluxPaperWitness.cornerAngle_mem' _ _ _)
    ⟨by linarith [Real.pi_pos], le_of_lt (by linarith [Real.pi_pos])⟩ (show Real.cos (T1.angleAt 2) = Real.cos (Real.pi / 2) from by rw [T1_cos2, Real.cos_pi_div_two])

theorem T1_alpha_le : T1.angleAt 0 ≤ Real.pi / 2 := by
  by_contra hh
  rw [not_le] at hh
  have := Real.cos_neg_of_pi_div_two_lt_of_lt hh
    (by linarith [(angle_mem' T1 0).2, Real.pi_pos] : T1.angleAt 0 < Real.pi + Real.pi / 2)
  rw [T1_cos0] at this; norm_num at this

theorem T_angle0 : T.angleAt 0 = 2 * T1.angleAt 0 := by
  have hc : Real.cos (2 * T1.angleAt 0) = 7 / 25 := by rw [Real.cos_two_mul, T1_cos0]; norm_num
  have h0 : 0 ≤ T1.angleAt 0 := (Erdos634.Draft.FluxPaperWitness.cornerAngle_mem' _ _ _).1
  exact Real.injOn_cos (Erdos634.Draft.FluxPaperWitness.cornerAngle_mem' _ _ _)
    ⟨by linarith, by linarith [T1_alpha_le]⟩ (T_cos0.trans hc.symm)

/-- all hypotheses of `Leaves.iso2` hold on this real 2-tile dissection -/
theorem iso2_witness : ∃ (N : ℕ) (D : CongruentDissection N) (α β : ℝ),
    TileAngles D α β (Real.pi / 2) ∧ TgtAngles D β β (2 * α) := by
  obtain ⟨D, hT, hM⟩ := exists_two
  have e1 : T.angleAt 1 = T1.angleAt 1 :=
    Real.injOn_cos (Erdos634.Draft.FluxPaperWitness.cornerAngle_mem' _ _ _)
      (Erdos634.Draft.FluxPaperWitness.cornerAngle_mem' _ _ _) (T_cos1.trans T1_cos1.symm)
  have e2 : T.angleAt 2 = T1.angleAt 1 :=
    Real.injOn_cos (Erdos634.Draft.FluxPaperWitness.cornerAngle_mem' _ _ _)
      (Erdos634.Draft.FluxPaperWitness.cornerAngle_mem' _ _ _) (T_cos2.trans T1_cos1.symm)
  refine ⟨2, D, T1.angleAt 0, T1.angleAt 1, ⟨1, ?_, ?_, ?_⟩,
    ⟨⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩, ?_, ?_, ?_⟩⟩
  · rw [hM]; rfl
  · rw [hM]; rfl
  · rw [hM]; exact T1_angle2
  · rw [hT]; exact e1
  · rw [hT]; exact e2
  · rw [hT]; exact T_angle0

end Erdos634.Draft.BRPFOwnWit6
