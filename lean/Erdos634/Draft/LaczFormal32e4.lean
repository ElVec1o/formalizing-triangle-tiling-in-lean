-- Draft/LaczFormal32e4.lean -- IRRATIONAL-ANGLE WITNESS for Laczkovich DCG 48 (2012) Lemma 3.2, Lean theorem `lemma32_tri`
-- (`LaczFormal32e2.lemma32_tri (D : CongruentDissection N) idx hidxA hirr`, conclusion: every tile angle lies in the Q-span of the target angles).
-- Witness: `FluxGRow3Witness.dissection` (N = 2): isosceles target B=(-2,0), C=(2,0), A=(0,1), cut at M=(0,0) into two mirror tiles with legs 2, 1,
-- tan alpha = 1/2.  Hypotheses PROVED on it: (hidxA) idx = identity, tile angles equal model angles (cosine comparison of explicit side lengths);
-- (hirr) `IrregularIdx`: corner counts B (1,0,0), C (1,0,0), M (0,2,0), A (0,0,2), so all three inequalities hold.
-- Also PROVED: alpha is not a rational multiple of pi (cos 2alpha = 3/5, Niven `Real.isIntegral_two_mul_cos_rat_mul_pi`).
-- HONESTY: the conclusion is only mildly nontrivial here: tile angles alpha, pi/2 - alpha, pi/2 are half-angles or equal to target angles
-- (alpha, alpha, pi - 2alpha).  The witness shows the hypotheses are satisfiable with irrational angles; it does not stress the Cramer step.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 48 (2012) Lemma 3.2, Remark 2.3), Beeson, Beeson-Zhang.
import Erdos634.Draft.LaczFormal32e3
import Erdos634.Draft.FluxGRow3Witness
import Erdos634.Draft.FluxERow2Sqfree

open scoped Classical
open Erdos634.Draft.LaczFormal.Thm21 Erdos634.AreaDet Erdos634.AngleThreshold
open Erdos634.Geometry Erdos634.CertCoord Erdos634.RegionDissection Erdos634.TilePlacement

namespace Erdos634.Draft.LaczFormal.RG4

open Erdos634.Draft.FluxGRow3Witness Erdos634.Draft.LaczFormal.RG

noncomputable abbrev WI := Erdos634.Draft.FluxGRow3Witness.dissection

theorem w_tile0 : WI.tile 0 = tile0 := rfl
theorem w_tile1 : WI.tile 1 = tile1 := rfl

theorem dmk (a b c d s : ℝ) (hs : 0 ≤ s) (h : (a - c) ^ 2 + (b - d) ^ 2 = s ^ 2) :
    dist (mkPt a b) (mkPt c d) = s :=
  Erdos634.Draft.CaseALemmaHPiFour.dist_mk a b c d s hs h

theorem s5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

/-- cosine of the corner at `B`/`C` of a tile: sides 2 (to M), sqrt 5 (to A), 1 (M to A). -/
theorem cos_corner0 (X : ℝ) (hX : X = -2 ∨ X = 2) :
    Real.cos (cornerAngle (mkPt 0 0) (mkPt X 0) (mkPt 0 1)) = 2 / Real.sqrt 5 := by
  have h5 : 0 < Real.sqrt 5 := by positivity
  have hX2 : X ^ 2 = 4 := by rcases hX with h | h <;> rw [h] <;> norm_num
  rw [cos_of_sides _ _ _ (by rw [dmk 0 0 X 0 2 (by norm_num) (by rw [show (0 - X)^2 = X^2 by ring]; linarith)]; norm_num)
      (by rw [dmk 0 1 X 0 (Real.sqrt 5) h5.le (by rw [s5]; nlinarith)]; exact h5.ne'),
    dmk 0 0 X 0 2 (by norm_num) (by rw [show (0 - X)^2 = X^2 by ring]; linarith),
    dmk 0 1 X 0 (Real.sqrt 5) h5.le (by rw [s5]; nlinarith),
    dmk 0 0 0 1 1 (by norm_num) (by norm_num)]
  field_simp
  nlinarith [s5]

theorem cos_cornerM (X : ℝ) (hX : X = -2 ∨ X = 2) :
    Real.cos (cornerAngle (mkPt 0 1) (mkPt 0 0) (mkPt X 0)) = 0 := by
  have h5 : 0 < Real.sqrt 5 := by positivity
  have hX2 : X ^ 2 = 4 := by rcases hX with h | h <;> rw [h] <;> norm_num
  have d1 : dist (mkPt 0 1) (mkPt (0:ℝ) 0) = 1 := dmk 0 1 0 0 1 (by norm_num) (by norm_num)
  have d2 : dist (mkPt X 0) (mkPt (0:ℝ) 0) = 2 := dmk X 0 0 0 2 (by norm_num) (by rw [sub_zero]; linarith)
  have d3 : dist (mkPt 0 1) (mkPt X 0) = Real.sqrt 5 := dmk 0 1 X 0 (Real.sqrt 5) h5.le (by rw [s5]; nlinarith)
  rw [cos_of_sides _ _ _ (by rw [d1]; norm_num) (by rw [d2]; norm_num), d1, d2, d3, s5]
  norm_num

theorem corner_eq_of_cos {p q r p' q' r' : Plane}
    (h : Real.cos (cornerAngle p q r) = Real.cos (cornerAngle p' q' r')) :
    cornerAngle p q r = cornerAngle p' q' r' := by
  have m1 : cornerAngle p q r ∈ Set.Icc 0 Real.pi :=
    ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
  have m2 : cornerAngle p' q' r' ∈ Set.Icc 0 Real.pi :=
    ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
  exact Real.injOn_cos m1 m2 h

theorem tile0_a0 : tile0.angleAt 0 = cornerAngle (mkPt 0 0) (mkPt (-2) 0) (mkPt 0 1) := by
  show cornerAngle (tile0.pts 1) (tile0.pts 0) (tile0.pts 2) = _
  rw [tile0_pts]; try rfl
theorem tile1_a0 : tile1.angleAt 0 = cornerAngle (mkPt 0 0) (mkPt 2 0) (mkPt 0 1) := by
  show cornerAngle (tile1.pts 1) (tile1.pts 0) (tile1.pts 2) = _
  rw [tile1_pts]; rfl
theorem tile0_a1 : tile0.angleAt 1 = cornerAngle (mkPt 0 1) (mkPt 0 0) (mkPt (-2) 0) := by
  show cornerAngle (tile0.pts 2) (tile0.pts 1) (tile0.pts 0) = _
  rw [tile0_pts]; try rfl
theorem tile1_a1 : tile1.angleAt 1 = cornerAngle (mkPt 0 1) (mkPt 0 0) (mkPt 2 0) := by
  show cornerAngle (tile1.pts 2) (tile1.pts 1) (tile1.pts 0) = _
  rw [tile1_pts]; rfl

theorem a0_eq : tile1.angleAt 0 = tile0.angleAt 0 := by
  rw [tile1_a0, tile0_a0]
  exact corner_eq_of_cos (by rw [cos_corner0 2 (Or.inr rfl), cos_corner0 (-2) (Or.inl rfl)])
theorem a1_eq : tile1.angleAt 1 = tile0.angleAt 1 := by
  rw [tile1_a1, tile0_a1]
  exact corner_eq_of_cos (by rw [cos_cornerM 2 (Or.inr rfl), cos_cornerM (-2) (Or.inl rfl)])
theorem a2_eq : tile1.angleAt 2 = tile0.angleAt 2 := by
  have h1 := Erdos634.Draft.LaczFormal.RG.angleAt_sum_t tile0
  have h2 := Erdos634.Draft.LaczFormal.RG.angleAt_sum_t tile1
  linarith [a0_eq, a1_eq]

theorem w_idxA : ∀ (i : Fin 2) (v : Fin 3),
    angleAt WI.model ((fun _ => (1 : Equiv.Perm (Fin 3))) i v) = angleAt (WI.tile i) v := by
  intro i v
  fin_cases i <;> fin_cases v
  · rfl
  · rfl
  · rfl
  · exact a0_eq.symm
  · exact a1_eq.symm
  · exact a2_eq.symm

theorem w_irr : IrregularIdx WI.toRegion (fun _ => 1) := by
  refine ⟨⟨mkPt (-2) 0, Erdos634.Draft.LaczFormal.RG.cntR_ne _ 0 1 ⟨0, ?_⟩ ?_⟩,
    ⟨mkPt (-2) 0, Erdos634.Draft.LaczFormal.RG.cntR_ne _ 0 2 ⟨0, ?_⟩ ?_⟩,
    ⟨mkPt 0 0, Erdos634.Draft.LaczFormal.RG.cntR_ne _ 1 2 ⟨0, ?_⟩ ?_⟩⟩
  · show tile0.pts 0 = _; rw [tile0_pts]; try rfl
  · intro i; fin_cases i
    · show tile0.pts 1 ≠ _; rw [tile0_pts]; exact Erdos634.Draft.LaczFormal.RG.mk_ne (Or.inl (by norm_num))
    · show tile1.pts 1 ≠ _; rw [tile1_pts]; exact Erdos634.Draft.LaczFormal.RG.mk_ne (Or.inl (by norm_num))
  · show tile0.pts 0 = _; rw [tile0_pts]; try rfl
  · intro i; fin_cases i
    · show tile0.pts 2 ≠ _; rw [tile0_pts]; exact Erdos634.Draft.LaczFormal.RG.mk_ne (Or.inl (by norm_num))
    · show tile1.pts 2 ≠ _; rw [tile1_pts]; exact Erdos634.Draft.LaczFormal.RG.mk_ne (Or.inl (by norm_num))
  · show tile0.pts 1 = _; rw [tile0_pts]; try rfl
  · intro i; fin_cases i
    · show tile0.pts 2 ≠ _; rw [tile0_pts]; exact Erdos634.Draft.LaczFormal.RG.mk_ne (Or.inr (by norm_num))
    · show tile1.pts 2 ≠ _; rw [tile1_pts]; exact Erdos634.Draft.LaczFormal.RG.mk_ne (Or.inr (by norm_num))

/-- **Instance of Lemma 3.2** (`lemma32_tri`) on the irrational-angle witness. -/
theorem witness_lemma32_irr :
    ∀ l : Fin 3, angleAt WI.model l ∈ Submodule.span ℚ (Set.range WI.target.angleAt) :=
  lemma32_tri WI (fun _ => 1) w_idxA w_irr

/-- alpha = angle of the tile at B is not a rational multiple of pi (Niven, `cos 2 alpha = 3/5`). -/
theorem alpha_irr : ¬ ∃ r : ℚ, tile0.angleAt 0 = (r : ℝ) * Real.pi := by
  rintro ⟨r, hr⟩
  have hc : Real.cos (tile0.angleAt 0) = 2 / Real.sqrt 5 := by
    rw [tile0_a0]; exact cos_corner0 (-2) (Or.inl rfl)
  have h2 : 2 * Real.cos (((2 * r : ℚ) : ℝ) * Real.pi) = 6 / 5 := by
    have : ((2 * r : ℚ) : ℝ) * Real.pi = 2 * tile0.angleAt 0 := by rw [hr]; push_cast; ring
    rw [this, Real.cos_two_mul, hc]
    have h5 : 0 < Real.sqrt 5 := by positivity
    rw [div_pow, s5]; norm_num
  have hint := Real.isIntegral_two_mul_cos_rat_mul_pi (2 * r)
  rw [h2] at hint
  obtain ⟨z, hz⟩ := hint.exists_int_iff_exists_rat.mp ⟨6 / 5, by push_cast; norm_num⟩
  have : (z : ℝ) * 5 = 6 := by rw [← hz]; norm_num
  have hz' : z * 5 = 6 := by exact_mod_cast this
  omega

#print axioms witness_lemma32_irr
#print axioms alpha_irr

end Erdos634.Draft.LaczFormal.RG4
