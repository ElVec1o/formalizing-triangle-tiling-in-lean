import Erdos634.Draft.BeesonFan9Wit31
import Erdos634.CellCoord
import Erdos634.CertCoord

/-!
# FAN10 audit witness: the hypotheses of `lemma36_geom` (Beeson-Rosu Lemma 36) hold on a real dissection

NOTE, UNAUDITED.  Credit: Beeson-Rosu (2607.23453 v3, Lemma 36), Beeson, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.
`lemma36_geom` has shape `(a, b, c) = lam (KM, K^2 - M^2, K^2)`, side `lam K^3`.  Witness: `(K, M, lam) = (2, 1, 8)`, tile `(16, 24, 32)` with
`cos alpha = 7/8` (Niven: `alpha/pi` irrational, and `gamma = 2 alpha + beta` so `alpha/beta` irrational), `cos gamma = -1/4`; the dissection is the scale-2
ladder (4 tiles) of the triangle `2 T`, whose side `pts 0 - pts 1` has length `64 = 8 * 2^3` and ends at acute corners.  (Note: this is an obtuse
dissection satisfying (i)-(iii), not an isosceles `(beta, beta, 3 alpha)` tiling; Theorem 37 excludes those for `j = 1`.)
`lemma36_applies`: the conclusion (no `b` edge on the side) holds there.
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.Geometry.Dissection Erdos634.SideWall Erdos634.Draft.BeesonFan
open Erdos634.CertCoord Erdos634.Subdivision Erdos634.Draft.BeesonFan9

noncomputable section

namespace Erdos634.Draft.BeesonFan10

local notation "s15" => Real.sqrt 15

theorem s15_sq : (s15) ^ 2 = 15 := Real.sq_sqrt (by norm_num)
theorem s15_pos : 0 < s15 := Real.sqrt_pos.mpr (by norm_num)

theorem det_T : det3 0 0 32 0 21 (3 * s15) ≠ 0 := by
  unfold det3
  have := s15_pos
  intro h
  nlinarith

def T : Tri := mkTri 0 0 32 0 21 (3 * s15) det_T

def Q4 : CongruentDissection (2 * 2) where
  toDissection := ladderDissection (mkPt 0 0) (mkPt 32 0) (mkPt 21 (3 * s15)) T.indep 2 (by norm_num)
  model := T
  tiles_congruent := fun n =>
    (ladderDissection_congruent (mkPt 0 0) (mkPt 32 0) (mkPt 21 (3 * s15)) T.indep 2 (by norm_num) n).symm

theorem Q4_target01 : Q4.target.pts 0 = mkPt 0 0 ∧ Q4.target.pts 1 = mkPt 64 0 ∧ Q4.target.pts 2 = mkPt 42 (6 * s15) := by
  refine ⟨rfl, ?_, ?_⟩
  · show P _ _ _ 2 0 = _
    unfold P
    ext i; fin_cases i <;> simp [mkPt] <;> norm_num
  · show P _ _ _ 0 2 = _
    unfold P
    ext i; fin_cases i <;> simp [mkPt] <;> ring

set_option maxHeartbeats 1600000 in
theorem lemma36_hyps_witness :
    ∃ D : CongruentDissection (2 * 2),
      dist (D.model.pts 1) (D.model.pts 2) = 8 * ((2 : ℝ) * 1) ∧
      dist (D.model.pts 0) (D.model.pts 2) = 8 * ((2 : ℝ) ^ 2 - 1 ^ 2) ∧
      dist (D.model.pts 0) (D.model.pts 1) = 8 * (2 : ℝ) ^ 2 ∧
      dist (D.target.pts 0) (D.target.pts (0 + 1)) = 8 * (2 : ℝ) ^ 3 ∧
      Real.pi / 2 < mA D 2 ∧ (¬ ∃ q : ℚ, mA D 0 = (q : ℝ) * mA D 1) ∧
      (∀ i, (D.tile i).localAngle (D.target.pts 0) ≠ mA D 2) ∧
      (∀ i, (D.tile i).localAngle (D.target.pts (0 + 1)) ≠ mA D 2) := by
  have hs := s15_sq
  have hp := s15_pos
  have m01 : dist (T.pts 0) (T.pts 1) ^ 2 = 32 ^ 2 := by
    show dist (mkPt 0 0) (mkPt 32 0) ^ 2 = _
    rw [dist_sq_mkPt]; norm_num
  have m12 : dist (T.pts 1) (T.pts 2) ^ 2 = 16 ^ 2 := by
    show dist (mkPt 32 0) (mkPt 21 (3 * s15)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination 9 * hs
  have m20 : dist (T.pts 2) (T.pts 0) ^ 2 = 24 ^ 2 := by
    show dist (mkPt 21 (3 * s15)) (mkPt 0 0) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination 9 * hs
  have v01 : dist (T.pts 0) (T.pts 1) = 32 := sq_to_val dist_nonneg (by norm_num) m01
  have v12 : dist (T.pts 1) (T.pts 2) = 16 := sq_to_val dist_nonneg (by norm_num) m12
  have v20 : dist (T.pts 2) (T.pts 0) = 24 := sq_to_val dist_nonneg (by norm_num) m20
  have v02 : dist (T.pts 0) (T.pts 2) = 24 := by rw [dist_comm]; exact v20
  have v21 : dist (T.pts 2) (T.pts 1) = 16 := by rw [dist_comm]; exact v12
  have v10 : dist (T.pts 1) (T.pts 0) = 32 := by rw [dist_comm]; exact v01
  have hne : ∀ x y : Fin 3, x ≠ y → T.pts x ≠ T.pts y := fun x y h hh => h (T.indep.injective hh)
  obtain ⟨t0, t1, t2⟩ := Q4_target01
  have g01 : dist (Q4.target.pts 0) (Q4.target.pts 1) = 64 := by
    rw [t0, t1]
    refine sq_to_val dist_nonneg (by norm_num) ?_
    rw [dist_sq_mkPt]; norm_num
  have g12 : dist (Q4.target.pts 1) (Q4.target.pts 2) ^ 2 = 32 ^ 2 := by
    rw [t1, t2, dist_sq_mkPt]; linear_combination 36 * hs
  have g20 : dist (Q4.target.pts 2) (Q4.target.pts 0) ^ 2 = 48 ^ 2 := by
    rw [t2, t0, dist_sq_mkPt]; linear_combination 36 * hs
  have g10 : dist (Q4.target.pts 1) (Q4.target.pts 0) = 64 := by rw [dist_comm]; exact g01
  have g21 : dist (Q4.target.pts 2) (Q4.target.pts 1) ^ 2 = 32 ^ 2 := by rw [dist_comm]; exact g12
  have g02 : dist (Q4.target.pts 0) (Q4.target.pts 2) ^ 2 = 48 ^ 2 := by rw [dist_comm]; exact g20
  have tne : ∀ x y : Fin 3, x ≠ y → Q4.target.pts x ≠ Q4.target.pts y := fun x y h hh =>
    h (Q4.target.indep.injective hh)
  -- angles
  have hγd : mA Q4 2 = cornerAngle (T.pts 0) (T.pts 2) (T.pts 1) := rfl
  have hαd : mA Q4 0 = cornerAngle (T.pts 1) (T.pts 0) (T.pts 2) := rfl
  have hβd : mA Q4 1 = cornerAngle (T.pts 2) (T.pts 1) (T.pts 0) := rfl
  have cg := cos_corner (T.pts 0) (T.pts 2) (T.pts 1) (hne 0 2 (by decide)) (hne 1 2 (by decide))
  rw [v02, v12, v01] at cg
  have ca := cos_corner (T.pts 1) (T.pts 0) (T.pts 2) (hne 1 0 (by decide)) (hne 2 0 (by decide))
  rw [v10, v20, v12] at ca
  have cb := cos_corner (T.pts 2) (T.pts 1) (T.pts 0) (hne 2 1 (by decide)) (hne 0 1 (by decide))
  rw [v21, v01, v20] at cb
  have cgv : Real.cos (mA Q4 2) = -1 / 4 := by rw [hγd]; linarith [cg]
  have cav : Real.cos (mA Q4 0) = 7 / 8 := by rw [hαd]; linarith [ca]
  have cbv : Real.cos (mA Q4 1) = 11 / 16 := by rw [hβd]; linarith [cb]
  have hsum := mA_sum Q4
  have n0 : 0 ≤ mA Q4 0 := EuclideanGeometry.angle_nonneg _ _ _
  have n1 : 0 ≤ mA Q4 1 := EuclideanGeometry.angle_nonneg _ _ _
  have n2 : 0 ≤ mA Q4 2 := EuclideanGeometry.angle_nonneg _ _ _
  have u0 : mA Q4 0 ≤ Real.pi := EuclideanGeometry.angle_le_pi _ _ _
  have u1 : mA Q4 1 ≤ Real.pi := EuclideanGeometry.angle_le_pi _ _ _
  have u2 : mA Q4 2 ≤ Real.pi := EuclideanGeometry.angle_le_pi _ _ _
  have hpi := Real.pi_pos
  have hγ : Real.pi / 2 < mA Q4 2 := by
    by_contra hc; push_neg at hc
    have := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hc
    linarith
  have hα2 : mA Q4 0 < Real.pi / 2 := by
    by_contra hc; push_neg at hc
    have := Real.cos_nonpos_of_pi_div_two_le_of_le hc (by linarith)
    linarith
  have hα0 : 0 < mA Q4 0 := by
    rcases n0.lt_or_eq with h | h
    · exact h
    · rw [← h, Real.cos_zero] at cav; norm_num at cav
  have hβ0 : 0 < mA Q4 1 := by
    rcases n1.lt_or_eq with h | h
    · exact h
    · rw [← h, Real.cos_zero] at cbv; norm_num at cbv
  -- gamma = 2 alpha + beta
  have sa := Real.sin_nonneg_of_nonneg_of_le_pi n0 u0
  have sb := Real.sin_nonneg_of_nonneg_of_le_pi n1 u1
  have sa2 : Real.sin (mA Q4 0) ^ 2 = 15 / 64 := by
    have := Real.sin_sq_add_cos_sq (mA Q4 0); rw [cav] at this; linarith
  have sb2 : Real.sin (mA Q4 1) ^ 2 = 135 / 256 := by
    have := Real.sin_sq_add_cos_sq (mA Q4 1); rw [cbv] at this; linarith
  have hP : Real.sin (mA Q4 0) * Real.sin (mA Q4 1) = 45 / 128 := by
    refine sq_to_val (mul_nonneg sa sb) (by norm_num) ?_
    rw [mul_pow, sa2, sb2]; norm_num
  have hc2 : Real.cos (2 * mA Q4 0 + mA Q4 1) = -1 / 4 := by
    rw [Real.cos_add, Real.cos_two_mul, Real.sin_two_mul, cav, cbv]
    nlinarith [hP]
  have hg : mA Q4 2 = 2 * mA Q4 0 + mA Q4 1 := by
    apply Real.injOn_cos ⟨n2, u2⟩ ⟨by linarith, by linarith⟩
    rw [cgv, hc2]
  -- Niven
  have hH : ¬ ∃ r : ℚ, mA Q4 0 = (r : ℝ) * Real.pi := by
    rintro ⟨r, hr⟩
    have := niven (θ := mA Q4 0) ⟨r, hr⟩ ⟨7 / 8, by rw [cav]; norm_num⟩
    rw [cav] at this
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    norm_num at this
  have hirr : ¬ ∃ q : ℚ, mA Q4 0 = (q : ℝ) * mA Q4 1 := by
    rintro ⟨q, hq⟩
    have hb : mA Q4 1 = (Real.pi - 3 * mA Q4 0) / 2 := by linarith
    rw [hb] at hq
    by_cases h2 : (3 : ℝ) * q + 2 = 0
    · have : (q : ℝ) = -2 / 3 := by linarith
      rw [this] at hq
      nlinarith
    · apply hH
      refine ⟨q / (3 * q + 2), ?_⟩
      push_cast
      rw [div_mul_eq_mul_div, eq_div_iff h2]
      linear_combination 2 * hq
  -- corners of the target are acute
  have c0 : cornerAngle (Q4.target.pts 1) (Q4.target.pts 0) (Q4.target.pts 2) < Real.pi / 2 :=
    corner_acute_of _ _ _ (tne _ _ (by decide)) (tne _ _ (by decide))
      (by rw [g12, show dist (Q4.target.pts 1) (Q4.target.pts 0) = 64 from g10, g20]; norm_num)
  have c1 : cornerAngle (Q4.target.pts 2) (Q4.target.pts 1) (Q4.target.pts 0) < Real.pi / 2 :=
    corner_acute_of _ _ _ (tne _ _ (by decide)) (tne _ _ (by decide))
      (by rw [g20, g21, show dist (Q4.target.pts 0) (Q4.target.pts 1) = 64 from g01]; norm_num)
  refine ⟨Q4, ?_, ?_, ?_, ?_, hγ, hirr, fun i h => ?_, fun i h => ?_⟩
  · show dist (T.pts 1) (T.pts 2) = _; rw [v12]; norm_num
  · show dist (T.pts 0) (T.pts 2) = _; rw [v02]; norm_num
  · show dist (T.pts 0) (T.pts 1) = _; rw [v01]; norm_num
  · show dist (Q4.target.pts 0) (Q4.target.pts 1) = _; rw [g01]; norm_num
  · have := (localAngle_le_corner Q4.toDissection i 0).trans_lt (c0.trans hγ)
    rw [h] at this; exact lt_irrefl _ this
  · have := (localAngle_le_corner Q4.toDissection i 1).trans_lt (c1.trans hγ)
    rw [show (0 : Fin 3) + 1 = 1 from rfl] at h
    rw [h] at this; exact lt_irrefl _ this

#print axioms lemma36_hyps_witness

/-- the conclusion of `lemma36_geom` on that real dissection: no `b` edge lies on the side. -/
theorem lemma36_applies :
    ∃ D : CongruentDissection (2 * 2), ∃ s : Fin 3, ∀ e, OnSide D s e → elen D e ≠ dist (D.model.pts 0) (D.model.pts 2) := by
  obtain ⟨D, hA, hB, hC, hL, hγ, hirr, hnoA, hnoC⟩ := lemma36_hyps_witness
  refine ⟨D, 0, ?_⟩
  exact lemma36_geom (by norm_num) D 0 (K := 2) (M := 1) (lam := 8) (by norm_num) (by norm_num)
    (by decide) (by norm_num) (by norm_num) (by simpa using hA) (by simpa using hB) (by simpa using hC)
    (by simpa using hL) hγ hirr hnoA hnoC

#print axioms lemma36_applies

end Erdos634.Draft.BeesonFan10
