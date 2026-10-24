import Erdos634.Draft.BeesonFan9Wit31
import Erdos634.CevianTiling28Bridge
import Erdos634.CertCoord

/-!
# FAN10 audit witness: the hypotheses of `lemma38_geom` (Beeson-Rosu Lemma 38 / Theorem 41 frame) hold on a real dissection

NOTE, UNAUDITED.  Credit: Beeson-Rosu (2607.23453 v3, Lemma 38, Theorem 41), Beeson (1206.2229 v4, Lemma 8), Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.
The kernel-checked 28-tiling (`CevianTiling28Bridge.dissection`; target sides `96, 112, 128`, tile `(16, 24, 32)`) has `3 alpha + 2 beta = pi`
(`cos alpha = 7/8`, `cos beta = 11/16`, `cos gamma = -1/4`), `alpha/pi` irrational (Niven), and target corners `alpha + beta, beta, 2 alpha` (cosines
`1/4, 11/16, 17/32`).  So every hypothesis of `lemma38_geom` holds on a real dissection (side `s = 0`, length 112), and its conclusion
(`>= 2` tile edges of length `c` on the side) is realized.  Hence `lemma38_geom` is NOT vacuous.  (Printed Theorem 41 still says: no `j = 1`
tiling of such a triangle; this one has `N = 28`, not `j^2 (...)` with `j = 1`.)
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.Geometry.Dissection Erdos634.SideWall Erdos634.Draft.BeesonFan
open Erdos634.CertCoord Erdos634.Draft.BeesonFan9

noncomputable section

namespace Erdos634.Draft.BeesonFan10

local notation "s15" => Real.sqrt 15

theorem s15_sq' : (s15) ^ 2 = 15 := Real.sq_sqrt (by norm_num)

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

theorem target28_pts :
    CevianTiling28Bridge.targetTri.pts 0 = mkPt 0 0 ∧ CevianTiling28Bridge.targetTri.pts 1 = mkPt 112 0 ∧
      CevianTiling28Bridge.targetTri.pts 2 = mkPt 24 (24 * s15) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp [CevianTiling28Bridge.targetTri, CevianTiling28Bridge.target, mkTri, CevianTiling28.t1, CevianTiling28.t2,
      CevianTiling28.t3, CevianTiling28.q1, CevianTiling28.q2, CevianTiling28.q3, Erdos634.Z15Real.toR,
      Erdos634.Z15Real.zx, Erdos634.Z15Real.zy, CevianTiling28Bridge.toZPt]

set_option maxHeartbeats 1600000 in
theorem lemma38_hyps_witness :
    ∃ D : CongruentDissection CevianTiling28.tiles.length,
      3 * mA D 0 + 2 * mA D 1 = Real.pi ∧ (¬ ∃ r : ℚ, mA D 0 = (r : ℝ) * Real.pi) ∧
      (∀ j : Fin 3, cornerAngle (D.target.pts (j + 1)) (D.target.pts j) (D.target.pts (j + 2)) = 2 * mA D 0 ∨
        cornerAngle (D.target.pts (j + 1)) (D.target.pts j) (D.target.pts (j + 2)) = mA D 1 ∨
        cornerAngle (D.target.pts (j + 1)) (D.target.pts j) (D.target.pts (j + 2)) = mA D 0 + mA D 1) ∧
      NotSingleEdge D.toDissection 0 ∧
      ((¬ ∃ n : ℕ, dist (D.model.pts 0) (D.model.pts 2) = n * dist (D.model.pts 1) (D.model.pts 2)) ∧
        (¬ ∃ n : ℕ, dist (D.model.pts 1) (D.model.pts 2) = n * dist (D.model.pts 0) (D.model.pts 2))) ∧
      dist (D.model.pts 1) (D.model.pts 2) < dist (D.model.pts 0) (D.model.pts 2) ∧
      dist (D.model.pts 0) (D.model.pts 2) < dist (D.model.pts 0) (D.model.pts 1) := by
  have hs := s15_sq'
  obtain ⟨m01, m12, m20⟩ := model28_sq
  set D : CongruentDissection CevianTiling28.tiles.length := CevianTiling28Bridge.dissection with hD
  have v01 : dist (D.model.pts 0) (D.model.pts 1) = 32 := sq_to_val dist_nonneg (by norm_num) (by rw [m01]; norm_num)
  have v12 : dist (D.model.pts 1) (D.model.pts 2) = 16 := sq_to_val dist_nonneg (by norm_num) (by rw [m12]; norm_num)
  have v20 : dist (D.model.pts 2) (D.model.pts 0) = 24 := sq_to_val dist_nonneg (by norm_num) (by rw [m20]; norm_num)
  have v02 : dist (D.model.pts 0) (D.model.pts 2) = 24 := by rw [dist_comm]; exact v20
  have v21 : dist (D.model.pts 2) (D.model.pts 1) = 16 := by rw [dist_comm]; exact v12
  have v10 : dist (D.model.pts 1) (D.model.pts 0) = 32 := by rw [dist_comm]; exact v01
  have hne : ∀ x y : Fin 3, x ≠ y → D.model.pts x ≠ D.model.pts y := fun x y h hh => h (D.model.indep.injective hh)
  have hγd : mA D 2 = cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) := rfl
  have hαd : mA D 0 = cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) := rfl
  have hβd : mA D 1 = cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) := rfl
  have cg := cos_corner (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) (hne 0 2 (by decide)) (hne 1 2 (by decide))
  rw [v02, v12, v01] at cg
  have ca := cos_corner (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) (hne 1 0 (by decide)) (hne 2 0 (by decide))
  rw [v10, v20, v12] at ca
  have cb := cos_corner (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) (hne 2 1 (by decide)) (hne 0 1 (by decide))
  rw [v21, v01, v20] at cb
  have cgv : Real.cos (mA D 2) = -1 / 4 := by rw [hγd]; linarith [cg]
  have cav : Real.cos (mA D 0) = 7 / 8 := by rw [hαd]; linarith [ca]
  have cbv : Real.cos (mA D 1) = 11 / 16 := by rw [hβd]; linarith [cb]
  have hsum := mA_sum D
  have n0 : 0 ≤ mA D 0 := EuclideanGeometry.angle_nonneg _ _ _
  have n1 : 0 ≤ mA D 1 := EuclideanGeometry.angle_nonneg _ _ _
  have n2 : 0 ≤ mA D 2 := EuclideanGeometry.angle_nonneg _ _ _
  have u0 : mA D 0 ≤ Real.pi := EuclideanGeometry.angle_le_pi _ _ _
  have u1 : mA D 1 ≤ Real.pi := EuclideanGeometry.angle_le_pi _ _ _
  have u2 : mA D 2 ≤ Real.pi := EuclideanGeometry.angle_le_pi _ _ _
  have hpi := Real.pi_pos
  have hα2 : mA D 0 < Real.pi / 2 := by
    by_contra hc; push_neg at hc
    have := Real.cos_nonpos_of_pi_div_two_le_of_le hc (by linarith)
    linarith
  have hγ : Real.pi / 2 < mA D 2 := by
    by_contra hc; push_neg at hc
    have := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hc
    linarith
  have sa := Real.sin_nonneg_of_nonneg_of_le_pi n0 u0
  have sb := Real.sin_nonneg_of_nonneg_of_le_pi n1 u1
  have sa2 : Real.sin (mA D 0) ^ 2 = 15 / 64 := by
    have := Real.sin_sq_add_cos_sq (mA D 0); rw [cav] at this; linarith
  have sb2 : Real.sin (mA D 1) ^ 2 = 135 / 256 := by
    have := Real.sin_sq_add_cos_sq (mA D 1); rw [cbv] at this; linarith
  have hP : Real.sin (mA D 0) * Real.sin (mA D 1) = 45 / 128 := by
    refine sq_to_val (mul_nonneg sa sb) (by norm_num) ?_
    rw [mul_pow, sa2, sb2]; norm_num
  have hc2 : Real.cos (2 * mA D 0 + mA D 1) = -1 / 4 := by
    rw [Real.cos_add, Real.cos_two_mul, Real.sin_two_mul, cav, cbv]
    nlinarith [hP]
  have hg : mA D 2 = 2 * mA D 0 + mA D 1 := by
    apply Real.injOn_cos ⟨n2, u2⟩ ⟨by linarith, by linarith⟩
    rw [cgv, hc2]
  have h3 : 3 * mA D 0 + 2 * mA D 1 = Real.pi := by linarith
  have hH : ¬ ∃ r : ℚ, mA D 0 = (r : ℝ) * Real.pi := by
    rintro ⟨r, hr⟩
    have := niven (θ := mA D 0) ⟨r, hr⟩ ⟨7 / 8, by rw [cav]; norm_num⟩
    rw [cav] at this
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    norm_num at this
  -- target
  obtain ⟨t0, t1, t2⟩ := target28_pts
  have hT : D.target = CevianTiling28Bridge.targetTri := rfl
  have T0 : D.target.pts 0 = mkPt 0 0 := by rw [hT]; exact t0
  have T1 : D.target.pts 1 = mkPt 112 0 := by rw [hT]; exact t1
  have T2 : D.target.pts 2 = mkPt 24 (24 * s15) := by rw [hT]; exact t2
  have g01 : dist (D.target.pts 0) (D.target.pts 1) = 112 := by
    rw [T0, T1]; refine sq_to_val dist_nonneg (by norm_num) ?_
    rw [dist_sq_mkPt]; norm_num
  have g12 : dist (D.target.pts 1) (D.target.pts 2) = 128 := by
    rw [T1, T2]; refine sq_to_val dist_nonneg (by norm_num) ?_
    rw [dist_sq_mkPt]; linear_combination 576 * hs
  have g20 : dist (D.target.pts 2) (D.target.pts 0) = 96 := by
    rw [T2, T0]; refine sq_to_val dist_nonneg (by norm_num) ?_
    rw [dist_sq_mkPt]; linear_combination 576 * hs
  have g10 : dist (D.target.pts 1) (D.target.pts 0) = 112 := by rw [dist_comm]; exact g01
  have g21 : dist (D.target.pts 2) (D.target.pts 1) = 128 := by rw [dist_comm]; exact g12
  have g02 : dist (D.target.pts 0) (D.target.pts 2) = 96 := by rw [dist_comm]; exact g20
  have tne : ∀ x y : Fin 3, x ≠ y → D.target.pts x ≠ D.target.pts y := fun x y h hh =>
    h (D.target.indep.injective hh)
  have cA0 := cos_corner (D.target.pts 1) (D.target.pts 0) (D.target.pts 2) (tne 1 0 (by decide)) (tne 2 0 (by decide))
  rw [g10, g20, g12] at cA0
  have cA1 := cos_corner (D.target.pts 2) (D.target.pts 1) (D.target.pts 0) (tne 2 1 (by decide)) (tne 0 1 (by decide))
  rw [g21, g01, g20] at cA1
  have cA2 := cos_corner (D.target.pts 0) (D.target.pts 2) (D.target.pts 1) (tne 0 2 (by decide)) (tne 1 2 (by decide))
  rw [g02, g12, g01] at cA2
  have k0 : Real.cos (cornerAngle (D.target.pts 1) (D.target.pts 0) (D.target.pts 2)) = 1 / 4 := by linarith [cA0]
  have k1 : Real.cos (cornerAngle (D.target.pts 2) (D.target.pts 1) (D.target.pts 0)) = 11 / 16 := by linarith [cA1]
  have k2 : Real.cos (cornerAngle (D.target.pts 0) (D.target.pts 2) (D.target.pts 1)) = 17 / 32 := by linarith [cA2]
  have b0 : 0 ≤ cornerAngle (D.target.pts 1) (D.target.pts 0) (D.target.pts 2) := EuclideanGeometry.angle_nonneg _ _ _
  have b1 : 0 ≤ cornerAngle (D.target.pts 2) (D.target.pts 1) (D.target.pts 0) := EuclideanGeometry.angle_nonneg _ _ _
  have b2 : 0 ≤ cornerAngle (D.target.pts 0) (D.target.pts 2) (D.target.pts 1) := EuclideanGeometry.angle_nonneg _ _ _
  have l0 : cornerAngle (D.target.pts 1) (D.target.pts 0) (D.target.pts 2) ≤ Real.pi := EuclideanGeometry.angle_le_pi _ _ _
  have l1 : cornerAngle (D.target.pts 2) (D.target.pts 1) (D.target.pts 0) ≤ Real.pi := EuclideanGeometry.angle_le_pi _ _ _
  have l2 : cornerAngle (D.target.pts 0) (D.target.pts 2) (D.target.pts 1) ≤ Real.pi := EuclideanGeometry.angle_le_pi _ _ _
  have e0 : cornerAngle (D.target.pts 1) (D.target.pts 0) (D.target.pts 2) = mA D 0 + mA D 1 := by
    apply Real.injOn_cos ⟨b0, l0⟩ ⟨by linarith, by linarith⟩
    rw [k0]
    have : mA D 0 + mA D 1 = Real.pi - mA D 2 := by linarith
    rw [this, Real.cos_pi_sub, cgv]; norm_num
  have e1 : cornerAngle (D.target.pts 2) (D.target.pts 1) (D.target.pts 0) = mA D 1 := by
    apply Real.injOn_cos ⟨b1, l1⟩ ⟨n1, u1⟩
    rw [k1, cbv]
  have e2 : cornerAngle (D.target.pts 0) (D.target.pts 2) (D.target.pts 1) = 2 * mA D 0 := by
    apply Real.injOn_cos ⟨b2, l2⟩ ⟨by linarith, by linarith⟩
    rw [k2, Real.cos_two_mul, cav]; norm_num
  refine ⟨D, h3, hH, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · right; right; exact e0
    · right; left; exact e1
    · left; exact e2
  · intro i j hij
    have hd : dist ((D.tile i).pts j) ((D.tile i).pts (j + 1)) = dist (D.target.pts 0) (D.target.pts (0 + 1)) := by
      rcases hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, dist_comm]
    have hel : elen D (i, j) = 112 := by
      have : (0 : Fin 3) + 1 = 1 := rfl
      show dist ((D.tile i).pts j) ((D.tile i).pts (j + 1)) = 112
      rw [hd, this, g01]
    rcases elen_cases D (i, j) with h | h | h <;> rw [h] at hel <;> linarith [v01, v02, v12]
  · constructor
    · rintro ⟨n, hn⟩
      rw [v02, v12] at hn
      have h : ((n * 2 : ℕ) : ℝ) = 3 := by push_cast; linarith
      have h' : n * 2 = 3 := by exact_mod_cast h
      omega
    · rintro ⟨n, hn⟩
      rw [v02, v12] at hn
      have h : ((n * 3 : ℕ) : ℝ) = 2 := by push_cast; linarith
      have h' : n * 3 = 2 := by exact_mod_cast h
      omega
  · rw [v12, v02]; norm_num
  · rw [v02, v01]; norm_num

#print axioms lemma38_hyps_witness

theorem lemma38_applies_on_28 :
    ∃ D : CongruentDissection CevianTiling28.tiles.length, ∃ p q r : ℕ, 2 ≤ r ∧
      dist (D.target.pts 0) (D.target.pts (0 + 1)) =
        p * dist (D.model.pts 1) (D.model.pts 2) + q * dist (D.model.pts 0) (D.model.pts 2) +
          r * dist (D.model.pts 0) (D.model.pts 1) := by
  obtain ⟨D, h3, H1, hshape, hv5, hiv, hab, hbc⟩ := lemma38_hyps_witness
  exact ⟨D, lemma38_geom (by simp [CevianTiling28.tiles]) D 0 h3 H1 hshape hv5 hiv hab hbc⟩

#print axioms lemma38_applies_on_28

end Erdos634.Draft.BeesonFan10
