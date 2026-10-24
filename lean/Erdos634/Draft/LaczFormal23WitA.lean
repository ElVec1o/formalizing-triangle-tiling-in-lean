-- Draft/LaczFormal23WitA.lean -- NON-VACUITY of the conclusion disjunction of `thm23_similar` (not `thm23_congruent`) (Laczkovich 1990, Thm 23):
-- the (pi/6,pi/6,2pi/3) triangle tiles the sqrt3 x 1 rectangle by EIGHT similar tiles (Fig. 8 of Laczkovich (1990), Sect. 5):
-- two big tiles (legs 1, base sqrt3) and six small tiles (legs sqrt3/3, base 1).  A genuine `SimilarRegionDissection 8` of `pgramSet`,
-- with no right angle, so `thm23_similar` returns the SECOND disjunct (T4pi); we also prove the triple directly.
-- HYGIENE CORRECTION: the eight tiles come in TWO scales (two big, six small), so they are SIMILAR, not congruent. This file witnesses `thm23_similar` ONLY; it is NOT a non-vacuity witness for `thm23_congruent`.
-- NOTE, UNAUDITED.  Credit: Laczkovich (Combinatorica 10 (1990), Sect. 5), Beeson-Zhang.
import Mathlib
import Erdos634.Draft.LaczFormal23ZA
import Erdos634.Draft.LaczFormal1990Z
import Erdos634.Draft.LaczFormal1990V
import Erdos634.Draft.LaczFormal1990R
import Erdos634.Draft.G3CAng
import Erdos634.Draft.FluxPaperWitness
import Erdos634.CoversGeneral
import Erdos634.AreaDet
import Erdos634.CertGeom

open Erdos634.Geometry Erdos634.CertCoord Erdos634.CertGeom MeasureTheory
open Erdos634.Laczkovich.L1990N (Rect)

namespace Erdos634.Laczkovich.L23WitA

local notation "S3" => Real.sqrt 3

theorem hs2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
theorem hs4 : Real.sqrt 3 ^ 4 = 9 := by
  have : Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
  rw [this, hs2]; norm_num
theorem hlo : (17 / 10 : ℝ) < Real.sqrt 3 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num
theorem hhi : Real.sqrt 3 < 9 / 5 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-! ## A rectangle is covered by triangles of the right total area -/

theorem isCompact_Rect (W H : ℝ) (hW : 0 < W) (hH : 0 < H) : IsCompact (Rect W H) := by
  have hcl : IsClosed (Rect W H) := by
    have e : Rect W H = {z : Plane | 0 ≤ z 0} ∩ {z : Plane | z 0 ≤ W} ∩ {z : Plane | 0 ≤ z 1} ∩ {z : Plane | z 1 ≤ H} := by
      ext z; simp [Rect, and_assoc]
    rw [e]
    refine (((isClosed_le continuous_const ?_).inter (isClosed_le ?_ continuous_const)).inter
      (isClosed_le continuous_const ?_)).inter (isClosed_le ?_ continuous_const) <;> fun_prop
  refine Metric.isCompact_of_isClosed_isBounded hcl ?_
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨W + H, fun z hz => ?_⟩
  obtain ⟨h0, h1, h2, h3⟩ := hz
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  rw [Real.sqrt_le_left (by positivity)]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  nlinarith

theorem interior_Rect_nonempty (W H : ℝ) (hW : 0 < W) (hH : 0 < H) : (interior (Rect W H)).Nonempty := by
  refine ⟨mkPt (W / 2) (H / 2), ?_⟩
  have c0 : Continuous (fun z : Plane => z 0) := by fun_prop
  have c1 : Continuous (fun z : Plane => z 1) := by fun_prop
  have hU : IsOpen {z : Plane | 0 < z 0 ∧ z 0 < W ∧ 0 < z 1 ∧ z 1 < H} :=
    (isOpen_lt continuous_const c0).inter ((isOpen_lt c0 continuous_const).inter
      ((isOpen_lt continuous_const c1).inter (isOpen_lt c1 continuous_const)))
  refine interior_maximal (t := {z : Plane | 0 < z 0 ∧ z 0 < W ∧ 0 < z 1 ∧ z 1 < H}) ?_ hU ?_
  · rintro z ⟨a, b, c, d⟩; exact ⟨a.le, b.le, c.le, d.le⟩
  · simp only [Set.mem_setOf_eq, mkPt_zero, mkPt_one]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem rect_covers {N : ℕ} (W H : ℝ) (hW : 0 < W) (hH : 0 < H) (tile : Fin N → Tri)
    (hsub : ∀ i k, (tile i).pts k ∈ Rect W H)
    (hdisj : Pairwise fun i j => Disjoint (interior (tile i).carrier) (interior (tile j).carrier))
    (hdet : ∑ i, |Erdos634.AreaDet.detTri (tile i)| = 2 * (W * H)) :
    (⋃ i, (tile i).carrier) = Rect W H := by
  have hv : ∑ i, volume (tile i).carrier = volume (Rect W H) := by
    simp only [Erdos634.AreaDet.volume_eq_det_mul, Erdos634.AreaDet.volume_stdCarrier_half]
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _), hdet,
      Erdos634.Laczkovich.L1990V.volume_Rect W H hW hH, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat, mul_right_comm, one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  exact covers_of_volume_general (Erdos634.Laczkovich.L1990R.convex_Rect W H hW hH) (isCompact_Rect W H hW hH)
    (interior_Rect_nonempty W H hW hH) (by rw [Erdos634.Laczkovich.L1990V.volume_Rect W H hW hH]; exact ENNReal.ofReal_ne_top)
    tile (fun i => convexHull_min (Set.range_subset_iff.mpr (hsub i)) (Erdos634.Laczkovich.L1990R.convex_Rect W H hW hH))
    hdisj hv

theorem mem_Rect_mk (x y W H : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ W) (h2 : 0 ≤ y) (h3 : y ≤ H) : mkPt x y ∈ Rect W H := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simpa

theorem lineFun_swap (px py qx qy : ℝ) (v : Plane) : lineFun qx qy px py v = - lineFun px py qx qy v := by
  simp only [lineFun_apply]; ring

theorem disj_of_line (t u : Tri) (px py qx qy : ℝ) (hne : px ≠ qx ∨ py ≠ qy)
    (h1 : ∀ k, lineFun px py qx qy (t.pts k) ≤ 0) (h2 : ∀ k, lineFun px py qx qy (u.pts k) ≥ 0) :
    Disjoint (interior t.carrier) (interior u.carrier) := by
  refine interiors_disjoint_of_separating (lineFun px py qx qy) (lineFun_linear_ne_zero hne) 0
    (le_of_forall_pts_le _ h1) ?_
  intro x hx
  have := le_of_forall_pts_le (t := u) (lineFun qx qy px py) (c := 0) (fun k => by rw [lineFun_swap]; linarith [h2 k]) x hx
  rw [lineFun_swap] at this; linarith

/-! ## angles from side lengths -/

theorem cos_ang (T : Tri) (a b d : ℝ) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (e0 : T.oppLen 0 = a) (e1 : T.oppLen 1 = b) (e2 : T.oppLen 2 = d) :
    Real.cos (T.angleAt 0) = (b ^ 2 + d ^ 2 - a ^ 2) / (2 * b * d) ∧
    Real.cos (T.angleAt 1) = (d ^ 2 + a ^ 2 - b ^ 2) / (2 * d * a) ∧
    Real.cos (T.angleAt 2) = (a ^ 2 + b ^ 2 - d ^ 2) / (2 * a * b) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Erdos634.Draft.G3CAng.cos_angleAt_opp T 0 (by rw [show (0 : Fin 3) + 1 = 1 from rfl, e1]; exact hb)
      (by rw [show (0 : Fin 3) + 2 = 2 from rfl, e2]; exact hd)]
    simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl, e0, e1, e2]
  · rw [Erdos634.Draft.G3CAng.cos_angleAt_opp T 1 (by rw [show (1 : Fin 3) + 1 = 2 from rfl, e2]; exact hd)
      (by rw [show (1 : Fin 3) + 2 = 0 from rfl, e0]; exact ha)]
    simp only [show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, e0, e1, e2]
  · rw [Erdos634.Draft.G3CAng.cos_angleAt_opp T 2 (by rw [show (2 : Fin 3) + 1 = 0 from rfl, e0]; exact ha)
      (by rw [show (2 : Fin 3) + 2 = 1 from rfl, e1]; exact hb)]
    simp only [show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl, e0, e1, e2]

theorem angleAt_of_cos' (T : Tri) (k : Fin 3) (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ Real.pi)
    (h : Real.cos (T.angleAt k) = Real.cos x) : T.angleAt k = x :=
  Real.injOn_cos (Erdos634.Draft.FluxPaperWitness.cornerAngle_mem' _ _ _) ⟨h0, h1⟩ h

theorem cos_base (c : ℝ) (hc : 0 < c) :
    (c ^ 2 + (c * Real.sqrt 3) ^ 2 - c ^ 2) / (2 * c * (c * Real.sqrt 3)) = Real.cos (Real.pi / 6) := by
  have hp : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [Real.cos_pi_div_six, div_eq_iff (by positivity)]
  ring

theorem cos_apex (c : ℝ) (hc : 0 < c) :
    (c ^ 2 + c ^ 2 - (c * Real.sqrt 3) ^ 2) / (2 * c * c) = Real.cos (2 * Real.pi / 3) := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three,
    div_eq_iff (by positivity)]
  linear_combination (-c ^ 2) * hs2

/-- Apex at vertex 2 (sides `c, c, c sqrt 3`). -/
theorem ang_a2 (T : Tri) (c : ℝ) (hc : 0 < c) (e0 : T.oppLen 0 = c) (e1 : T.oppLen 1 = c)
    (e2 : T.oppLen 2 = c * Real.sqrt 3) :
    T.angleAt 0 = Real.pi / 6 ∧ T.angleAt 1 = Real.pi / 6 ∧ T.angleAt 2 = 2 * Real.pi / 3 := by
  have hp : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hpi := Real.pi_pos
  obtain ⟨k0, k1, k2⟩ := cos_ang T c c (c * Real.sqrt 3) hc hc (by positivity) e0 e1 e2
  refine ⟨?_, ?_, ?_⟩
  · refine angleAt_of_cos' T 0 _ (by positivity) (by linarith) ?_
    rw [k0, Real.cos_pi_div_six, div_eq_iff (by positivity)]; ring
  · refine angleAt_of_cos' T 1 _ (by positivity) (by linarith) ?_
    rw [k1, Real.cos_pi_div_six, div_eq_iff (by positivity)]; ring
  · refine angleAt_of_cos' T 2 _ (by positivity) (by linarith) ?_
    rw [k2, ← cos_apex c hc]

/-- Apex at vertex 1 (sides `c, c sqrt 3, c`). -/
theorem ang_a1 (T : Tri) (c : ℝ) (hc : 0 < c) (e0 : T.oppLen 0 = c) (e1 : T.oppLen 1 = c * Real.sqrt 3)
    (e2 : T.oppLen 2 = c) :
    T.angleAt 0 = Real.pi / 6 ∧ T.angleAt 1 = 2 * Real.pi / 3 ∧ T.angleAt 2 = Real.pi / 6 := by
  have hp : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hpi := Real.pi_pos
  obtain ⟨k0, k1, k2⟩ := cos_ang T c (c * Real.sqrt 3) c hc (by positivity) hc e0 e1 e2
  refine ⟨?_, ?_, ?_⟩
  · refine angleAt_of_cos' T 0 _ (by positivity) (by linarith) ?_
    rw [k0, Real.cos_pi_div_six, div_eq_iff (by positivity)]; ring
  · refine angleAt_of_cos' T 1 _ (by positivity) (by linarith) ?_
    rw [k1, ← cos_apex c hc]
  · refine angleAt_of_cos' T 2 _ (by positivity) (by linarith) ?_
    rw [k2, Real.cos_pi_div_six, div_eq_iff (by positivity)]; ring

theorem opp0_mk (x0 y0 x1 y1 x2 y2 : ℝ) (h : det3 x0 y0 x1 y1 x2 y2 ≠ 0) (L : ℝ) (hL : 0 ≤ L)
    (hh : (x1 - x2) ^ 2 + (y1 - y2) ^ 2 = L ^ 2) : (mkTri x0 y0 x1 y1 x2 y2 h).oppLen 0 = L := by
  show dist (mkPt x1 y1) (mkPt x2 y2) = L
  exact (sq_eq_sq₀ dist_nonneg hL).mp (by rw [dist_sq_mkPt]; exact hh)
theorem opp1_mk (x0 y0 x1 y1 x2 y2 : ℝ) (h : det3 x0 y0 x1 y1 x2 y2 ≠ 0) (L : ℝ) (hL : 0 ≤ L)
    (hh : (x2 - x0) ^ 2 + (y2 - y0) ^ 2 = L ^ 2) : (mkTri x0 y0 x1 y1 x2 y2 h).oppLen 1 = L := by
  show dist (mkPt x2 y2) (mkPt x0 y0) = L
  exact (sq_eq_sq₀ dist_nonneg hL).mp (by rw [dist_sq_mkPt]; exact hh)
theorem opp2_mk (x0 y0 x1 y1 x2 y2 : ℝ) (h : det3 x0 y0 x1 y1 x2 y2 ≠ 0) (L : ℝ) (hL : 0 ≤ L)
    (hh : (x0 - x1) ^ 2 + (y0 - y1) ^ 2 = L ^ 2) : (mkTri x0 y0 x1 y1 x2 y2 h).oppLen 2 = L := by
  show dist (mkPt x0 y0) (mkPt x1 y1) = L
  exact (sq_eq_sq₀ dist_nonneg hL).mp (by rw [dist_sq_mkPt]; exact hh)


theorem d0 : det3 0 1 S3 1 (S3/2) (1/2) ≠ 0 := by
  intro h; unfold det3 at h; nlinarith [hs2, hlo, hhi]

noncomputable def t0 : Tri := mkTri 0 1 S3 1 (S3/2) (1/2) d0

theorem dv0 : Erdos634.AreaDet.detTri t0 = (0 : ℝ) + (-1/2 : ℝ) * S3 := by
  rw [t0, Erdos634.CertCoord.detTri_mkTri]; unfold det3; nlinarith [hs2]

theorem ad0 : |Erdos634.AreaDet.detTri t0| = (0 : ℝ) + (1/2 : ℝ) * S3 := by
  rw [dv0, abs_of_neg (by nlinarith [hlo, hhi])]; ring

theorem o0_0 : t0.oppLen 0 = 1 := by
  rw [t0]; exact opp0_mk _ _ _ _ _ _ _ _ (by positivity) (by nlinarith [hs2, hs4])

theorem o0_1 : t0.oppLen 1 = 1 := by
  rw [t0]; exact opp1_mk _ _ _ _ _ _ _ _ (by positivity) (by nlinarith [hs2, hs4])

theorem o0_2 : t0.oppLen 2 = 1 * S3 := by
  rw [t0]; exact opp2_mk _ _ _ _ _ _ _ _ (by positivity) (by nlinarith [hs2, hs4])

theorem an0 : t0.angleAt 0 = Real.pi / 6 ∧ t0.angleAt 1 = Real.pi / 6 ∧ t0.angleAt 2 = 2 * Real.pi / 3 :=
  ang_a2 t0 1 (by positivity) o0_0 o0_1 o0_2

theorem v0 : ∀ k, (t0).pts k ∈ Rect S3 1 := by
  intro k; rw [t0]; fin_cases k <;> exact mem_Rect_mk _ _ _ _ (by linarith [hlo, hhi]) (by linarith [hlo, hhi]) (by linarith [hlo, hhi]) (by linarith [hlo, hhi])

theorem d1 : det3 0 0 S3 0 (S3/2) (1/2) ≠ 0 := by
  intro h; unfold det3 at h; nlinarith [hs2, hlo, hhi]

noncomputable def t1 : Tri := mkTri 0 0 S3 0 (S3/2) (1/2) d1

theorem dv1 : Erdos634.AreaDet.detTri t1 = (0 : ℝ) + (1/2 : ℝ) * S3 := by
  rw [t1, Erdos634.CertCoord.detTri_mkTri]; unfold det3; nlinarith [hs2]

theorem ad1 : |Erdos634.AreaDet.detTri t1| = (0 : ℝ) + (1/2 : ℝ) * S3 := by
  rw [dv1]; exact abs_of_pos (by nlinarith [hlo, hhi])

theorem o1_0 : t1.oppLen 0 = 1 := by
  rw [t1]; exact opp0_mk _ _ _ _ _ _ _ _ (by positivity) (by nlinarith [hs2, hs4])

theorem o1_1 : t1.oppLen 1 = 1 := by
  rw [t1]; exact opp1_mk _ _ _ _ _ _ _ _ (by positivity) (by nlinarith [hs2, hs4])

theorem o1_2 : t1.oppLen 2 = 1 * S3 := by
  rw [t1]; exact opp2_mk _ _ _ _ _ _ _ _ (by positivity) (by nlinarith [hs2, hs4])

theorem an1 : t1.angleAt 0 = Real.pi / 6 ∧ t1.angleAt 1 = Real.pi / 6 ∧ t1.angleAt 2 = 2 * Real.pi / 3 :=
  ang_a2 t1 1 (by positivity) o1_0 o1_1 o1_2

theorem v1 : ∀ k, (t1).pts k ∈ Rect S3 1 := by
  intro k; rw [t1]; fin_cases k <;> exact mem_Rect_mk _ _ _ _ (by linarith [hlo, hhi]) (by linarith [hlo, hhi]) (by linarith [hlo, hhi]) (by linarith [hlo, hhi])

theorem d2 : det3 0 0 0 1 (S3/6) (1/2) ≠ 0 := by
  intro h; unfold det3 at h; nlinarith [hs2, hlo, hhi]

noncomputable def t2 : Tri := mkTri 0 0 0 1 (S3/6) (1/2) d2

theorem dv2 : Erdos634.AreaDet.detTri t2 = (0 : ℝ) + (-1/6 : ℝ) * S3 := by
  rw [t2, Erdos634.CertCoord.detTri_mkTri]; unfold det3; nlinarith [hs2]

theorem ad2 : |Erdos634.AreaDet.detTri t2| = (0 : ℝ) + (1/6 : ℝ) * S3 := by
  rw [dv2, abs_of_neg (by nlinarith [hlo, hhi])]; ring

theorem o2_0 : t2.oppLen 0 = (S3/3) := by
  rw [t2]; exact opp0_mk _ _ _ _ _ _ _ _ (by positivity) (by nlinarith [hs2, hs4])

theorem o2_1 : t2.oppLen 1 = (S3/3) := by
  rw [t2]; exact opp1_mk _ _ _ _ _ _ _ _ (by positivity) (by nlinarith [hs2, hs4])

theorem o2_2 : t2.oppLen 2 = (S3/3) * S3 := by
  rw [t2]; exact opp2_mk _ _ _ _ _ _ _ _ (by positivity) (by nlinarith [hs2, hs4])

theorem an2 : t2.angleAt 0 = Real.pi / 6 ∧ t2.angleAt 1 = Real.pi / 6 ∧ t2.angleAt 2 = 2 * Real.pi / 3 :=
  ang_a2 t2 (S3/3) (by positivity) o2_0 o2_1 o2_2

theorem v2 : ∀ k, (t2).pts k ∈ Rect S3 1 := by
  intro k; rw [t2]; fin_cases k <;> exact mem_Rect_mk _ _ _ _ (by linarith [hlo, hhi]) (by linarith [hlo, hhi]) (by linarith [hlo, hhi]) (by linarith [hlo, hhi])

theorem d3 : det3 0 0 (S3/6) (1/2) (S3/2) (1/2) ≠ 0 := by
  intro h; unfold det3 at h; nlinarith [hs2, hlo, hhi]

noncomputable def t3 : Tri := mkTri 0 0 (S3/6) (1/2) (S3/2) (1/2) d3

theorem dv3 : Erdos634.AreaDet.detTri t3 = (0 : ℝ) + (-1/6 : ℝ) * S3 := by
  rw [t3, Erdos634.CertCoord.detTri_mkTri]; unfold det3; nlinarith [hs2]

theorem ad3 : |Erdos634.AreaDet.detTri t3| = (0 : ℝ) + (1/6 : ℝ) * S3 := by
  rw [dv3, abs_of_neg (by nlinarith [hlo, hhi])]; ring

theorem o3_0 : t3.oppLen 0 = (S3/3) := by
  rw [t3]; exact opp0_mk _ _ _ _ _ _ _ _ (by positivity) (by nlinarith [hs2, hs4])

theorem o3_1 : t3.oppLen 1 = (S3/3) * S3 := by
  rw [t3]; exact opp1_mk _ _ _ _ _ _ _ _ (by positivity) (by nlinarith [hs2, hs4])

theorem o3_2 : t3.oppLen 2 = (S3/3) := by
  rw [t3]; exact opp2_mk _ _ _ _ _ _ _ _ (by positivity) (by nlinarith [hs2, hs4])

theorem an3 : t3.angleAt 0 = Real.pi / 6 ∧ t3.angleAt 1 = 2 * Real.pi / 3 ∧ t3.angleAt 2 = Real.pi / 6 :=
  ang_a1 t3 (S3/3) (by positivity) o3_0 o3_1 o3_2

theorem v3 : ∀ k, (t3).pts k ∈ Rect S3 1 := by
  intro k; rw [t3]; fin_cases k <;> exact mem_Rect_mk _ _ _ _ (by linarith [hlo, hhi]) (by linarith [hlo, hhi]) (by linarith [hlo, hhi]) (by linarith [hlo, hhi])

theorem d4 : det3 0 1 (S3/6) (1/2) (S3/2) (1/2) ≠ 0 := by
  intro h; unfold det3 at h; nlinarith [hs2, hlo, hhi]

noncomputable def t4 : Tri := mkTri 0 1 (S3/6) (1/2) (S3/2) (1/2) d4

theorem dv4 : Erdos634.AreaDet.detTri t4 = (0 : ℝ) + (1/6 : ℝ) * S3 := by
  rw [t4, Erdos634.CertCoord.detTri_mkTri]; unfold det3; nlinarith [hs2]

theorem ad4 : |Erdos634.AreaDet.detTri t4| = (0 : ℝ) + (1/6 : ℝ) * S3 := by
  rw [dv4]; exact abs_of_pos (by nlinarith [hlo, hhi])

theorem o4_0 : t4.oppLen 0 = (S3/3) := by
  rw [t4]; exact opp0_mk _ _ _ _ _ _ _ _ (by positivity) (by nlinarith [hs2, hs4])

theorem o4_1 : t4.oppLen 1 = (S3/3) * S3 := by
  rw [t4]; exact opp1_mk _ _ _ _ _ _ _ _ (by positivity) (by nlinarith [hs2, hs4])

theorem o4_2 : t4.oppLen 2 = (S3/3) := by
  rw [t4]; exact opp2_mk _ _ _ _ _ _ _ _ (by positivity) (by nlinarith [hs2, hs4])

theorem an4 : t4.angleAt 0 = Real.pi / 6 ∧ t4.angleAt 1 = 2 * Real.pi / 3 ∧ t4.angleAt 2 = Real.pi / 6 :=
  ang_a1 t4 (S3/3) (by positivity) o4_0 o4_1 o4_2

theorem v4 : ∀ k, (t4).pts k ∈ Rect S3 1 := by
  intro k; rw [t4]; fin_cases k <;> exact mem_Rect_mk _ _ _ _ (by linarith [hlo, hhi]) (by linarith [hlo, hhi]) (by linarith [hlo, hhi]) (by linarith [hlo, hhi])

theorem d5 : det3 S3 0 S3 1 (5*S3/6) (1/2) ≠ 0 := by
  intro h; unfold det3 at h; nlinarith [hs2, hlo, hhi]

noncomputable def t5 : Tri := mkTri S3 0 S3 1 (5*S3/6) (1/2) d5

theorem dv5 : Erdos634.AreaDet.detTri t5 = (0 : ℝ) + (1/6 : ℝ) * S3 := by
  rw [t5, Erdos634.CertCoord.detTri_mkTri]; unfold det3; nlinarith [hs2]

theorem ad5 : |Erdos634.AreaDet.detTri t5| = (0 : ℝ) + (1/6 : ℝ) * S3 := by
  rw [dv5]; exact abs_of_pos (by nlinarith [hlo, hhi])

theorem o5_0 : t5.oppLen 0 = (S3/3) := by
  rw [t5]; exact opp0_mk _ _ _ _ _ _ _ _ (by positivity) (by nlinarith [hs2, hs4])

theorem o5_1 : t5.oppLen 1 = (S3/3) := by
  rw [t5]; exact opp1_mk _ _ _ _ _ _ _ _ (by positivity) (by nlinarith [hs2, hs4])

theorem o5_2 : t5.oppLen 2 = (S3/3) * S3 := by
  rw [t5]; exact opp2_mk _ _ _ _ _ _ _ _ (by positivity) (by nlinarith [hs2, hs4])

theorem an5 : t5.angleAt 0 = Real.pi / 6 ∧ t5.angleAt 1 = Real.pi / 6 ∧ t5.angleAt 2 = 2 * Real.pi / 3 :=
  ang_a2 t5 (S3/3) (by positivity) o5_0 o5_1 o5_2

theorem v5 : ∀ k, (t5).pts k ∈ Rect S3 1 := by
  intro k; rw [t5]; fin_cases k <;> exact mem_Rect_mk _ _ _ _ (by linarith [hlo, hhi]) (by linarith [hlo, hhi]) (by linarith [hlo, hhi]) (by linarith [hlo, hhi])

theorem d6 : det3 S3 0 (5*S3/6) (1/2) (S3/2) (1/2) ≠ 0 := by
  intro h; unfold det3 at h; nlinarith [hs2, hlo, hhi]

noncomputable def t6 : Tri := mkTri S3 0 (5*S3/6) (1/2) (S3/2) (1/2) d6

theorem dv6 : Erdos634.AreaDet.detTri t6 = (0 : ℝ) + (1/6 : ℝ) * S3 := by
  rw [t6, Erdos634.CertCoord.detTri_mkTri]; unfold det3; nlinarith [hs2]

theorem ad6 : |Erdos634.AreaDet.detTri t6| = (0 : ℝ) + (1/6 : ℝ) * S3 := by
  rw [dv6]; exact abs_of_pos (by nlinarith [hlo, hhi])

theorem o6_0 : t6.oppLen 0 = (S3/3) := by
  rw [t6]; exact opp0_mk _ _ _ _ _ _ _ _ (by positivity) (by nlinarith [hs2, hs4])

theorem o6_1 : t6.oppLen 1 = (S3/3) * S3 := by
  rw [t6]; exact opp1_mk _ _ _ _ _ _ _ _ (by positivity) (by nlinarith [hs2, hs4])

theorem o6_2 : t6.oppLen 2 = (S3/3) := by
  rw [t6]; exact opp2_mk _ _ _ _ _ _ _ _ (by positivity) (by nlinarith [hs2, hs4])

theorem an6 : t6.angleAt 0 = Real.pi / 6 ∧ t6.angleAt 1 = 2 * Real.pi / 3 ∧ t6.angleAt 2 = Real.pi / 6 :=
  ang_a1 t6 (S3/3) (by positivity) o6_0 o6_1 o6_2

theorem v6 : ∀ k, (t6).pts k ∈ Rect S3 1 := by
  intro k; rw [t6]; fin_cases k <;> exact mem_Rect_mk _ _ _ _ (by linarith [hlo, hhi]) (by linarith [hlo, hhi]) (by linarith [hlo, hhi]) (by linarith [hlo, hhi])

theorem d7 : det3 S3 1 (5*S3/6) (1/2) (S3/2) (1/2) ≠ 0 := by
  intro h; unfold det3 at h; nlinarith [hs2, hlo, hhi]

noncomputable def t7 : Tri := mkTri S3 1 (5*S3/6) (1/2) (S3/2) (1/2) d7

theorem dv7 : Erdos634.AreaDet.detTri t7 = (0 : ℝ) + (-1/6 : ℝ) * S3 := by
  rw [t7, Erdos634.CertCoord.detTri_mkTri]; unfold det3; nlinarith [hs2]

theorem ad7 : |Erdos634.AreaDet.detTri t7| = (0 : ℝ) + (1/6 : ℝ) * S3 := by
  rw [dv7, abs_of_neg (by nlinarith [hlo, hhi])]; ring

theorem o7_0 : t7.oppLen 0 = (S3/3) := by
  rw [t7]; exact opp0_mk _ _ _ _ _ _ _ _ (by positivity) (by nlinarith [hs2, hs4])

theorem o7_1 : t7.oppLen 1 = (S3/3) * S3 := by
  rw [t7]; exact opp1_mk _ _ _ _ _ _ _ _ (by positivity) (by nlinarith [hs2, hs4])

theorem o7_2 : t7.oppLen 2 = (S3/3) := by
  rw [t7]; exact opp2_mk _ _ _ _ _ _ _ _ (by positivity) (by nlinarith [hs2, hs4])

theorem an7 : t7.angleAt 0 = Real.pi / 6 ∧ t7.angleAt 1 = 2 * Real.pi / 3 ∧ t7.angleAt 2 = Real.pi / 6 :=
  ang_a1 t7 (S3/3) (by positivity) o7_0 o7_1 o7_2

theorem v7 : ∀ k, (t7).pts k ∈ Rect S3 1 := by
  intro k; rw [t7]; fin_cases k <;> exact mem_Rect_mk _ _ _ _ (by linarith [hlo, hhi]) (by linarith [hlo, hhi]) (by linarith [hlo, hhi]) (by linarith [hlo, hhi])

theorem sep_0_1 : Disjoint (interior t0.carrier) (interior t1.carrier) :=
  disj_of_line t0 t1 S3 1 (S3/2) (1/2) (Or.inl (by intro h; linarith [hlo]))
    (by intro k; rw [t0]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])
    (by intro k; rw [t1]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])

theorem sep_0_2 : Disjoint (interior t0.carrier) (interior t2.carrier) :=
  disj_of_line t0 t2 (S3/2) (1/2) 0 1 (Or.inl (by intro h; linarith [hlo]))
    (by intro k; rw [t0]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])
    (by intro k; rw [t2]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])

theorem sep_0_3 : Disjoint (interior t0.carrier) (interior t3.carrier) :=
  disj_of_line t0 t3 (S3/2) (1/2) 0 1 (Or.inl (by intro h; linarith [hlo]))
    (by intro k; rw [t0]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])
    (by intro k; rw [t3]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])

theorem sep_0_4 : Disjoint (interior t0.carrier) (interior t4.carrier) :=
  disj_of_line t0 t4 (S3/2) (1/2) 0 1 (Or.inl (by intro h; linarith [hlo]))
    (by intro k; rw [t0]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])
    (by intro k; rw [t4]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])

theorem sep_0_5 : Disjoint (interior t0.carrier) (interior t5.carrier) :=
  disj_of_line t0 t5 S3 1 (S3/2) (1/2) (Or.inl (by intro h; linarith [hlo]))
    (by intro k; rw [t0]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])
    (by intro k; rw [t5]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])

theorem sep_0_6 : Disjoint (interior t0.carrier) (interior t6.carrier) :=
  disj_of_line t0 t6 S3 1 (S3/2) (1/2) (Or.inl (by intro h; linarith [hlo]))
    (by intro k; rw [t0]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])
    (by intro k; rw [t6]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])

theorem sep_0_7 : Disjoint (interior t0.carrier) (interior t7.carrier) :=
  disj_of_line t0 t7 S3 1 (S3/2) (1/2) (Or.inl (by intro h; linarith [hlo]))
    (by intro k; rw [t0]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])
    (by intro k; rw [t7]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])

theorem sep_1_2 : Disjoint (interior t1.carrier) (interior t2.carrier) :=
  disj_of_line t1 t2 0 0 (S3/2) (1/2) (Or.inl (by intro h; linarith [hlo]))
    (by intro k; rw [t1]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])
    (by intro k; rw [t2]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])

theorem sep_1_3 : Disjoint (interior t1.carrier) (interior t3.carrier) :=
  disj_of_line t1 t3 0 0 (S3/2) (1/2) (Or.inl (by intro h; linarith [hlo]))
    (by intro k; rw [t1]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])
    (by intro k; rw [t3]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])

theorem sep_1_4 : Disjoint (interior t1.carrier) (interior t4.carrier) :=
  disj_of_line t1 t4 0 0 (S3/2) (1/2) (Or.inl (by intro h; linarith [hlo]))
    (by intro k; rw [t1]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])
    (by intro k; rw [t4]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])

theorem sep_1_5 : Disjoint (interior t1.carrier) (interior t5.carrier) :=
  disj_of_line t1 t5 (S3/2) (1/2) S3 0 (Or.inl (by intro h; linarith [hlo]))
    (by intro k; rw [t1]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])
    (by intro k; rw [t5]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])

theorem sep_1_6 : Disjoint (interior t1.carrier) (interior t6.carrier) :=
  disj_of_line t1 t6 (S3/2) (1/2) S3 0 (Or.inl (by intro h; linarith [hlo]))
    (by intro k; rw [t1]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])
    (by intro k; rw [t6]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])

theorem sep_1_7 : Disjoint (interior t1.carrier) (interior t7.carrier) :=
  disj_of_line t1 t7 (S3/2) (1/2) S3 0 (Or.inl (by intro h; linarith [hlo]))
    (by intro k; rw [t1]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])
    (by intro k; rw [t7]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])

theorem sep_2_3 : Disjoint (interior t2.carrier) (interior t3.carrier) :=
  disj_of_line t2 t3 (S3/6) (1/2) 0 0 (Or.inl (by intro h; linarith [hlo]))
    (by intro k; rw [t2]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])
    (by intro k; rw [t3]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])

theorem sep_2_4 : Disjoint (interior t2.carrier) (interior t4.carrier) :=
  disj_of_line t2 t4 0 1 (S3/6) (1/2) (Or.inl (by intro h; linarith [hlo]))
    (by intro k; rw [t2]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])
    (by intro k; rw [t4]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])

theorem sep_2_5 : Disjoint (interior t2.carrier) (interior t5.carrier) :=
  disj_of_line t2 t5 0 1 (S3/6) (1/2) (Or.inl (by intro h; linarith [hlo]))
    (by intro k; rw [t2]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])
    (by intro k; rw [t5]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])

theorem sep_2_6 : Disjoint (interior t2.carrier) (interior t6.carrier) :=
  disj_of_line t2 t6 0 1 (S3/6) (1/2) (Or.inl (by intro h; linarith [hlo]))
    (by intro k; rw [t2]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])
    (by intro k; rw [t6]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])

theorem sep_2_7 : Disjoint (interior t2.carrier) (interior t7.carrier) :=
  disj_of_line t2 t7 0 1 (S3/6) (1/2) (Or.inl (by intro h; linarith [hlo]))
    (by intro k; rw [t2]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])
    (by intro k; rw [t7]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])

theorem sep_3_4 : Disjoint (interior t3.carrier) (interior t4.carrier) :=
  disj_of_line t3 t4 (S3/6) (1/2) (S3/2) (1/2) (Or.inl (by intro h; linarith [hlo]))
    (by intro k; rw [t3]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])
    (by intro k; rw [t4]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])

theorem sep_3_5 : Disjoint (interior t3.carrier) (interior t5.carrier) :=
  disj_of_line t3 t5 (S3/2) (1/2) 0 0 (Or.inl (by intro h; linarith [hlo]))
    (by intro k; rw [t3]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])
    (by intro k; rw [t5]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])

theorem sep_3_6 : Disjoint (interior t3.carrier) (interior t6.carrier) :=
  disj_of_line t3 t6 (S3/2) (1/2) 0 0 (Or.inl (by intro h; linarith [hlo]))
    (by intro k; rw [t3]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])
    (by intro k; rw [t6]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])

theorem sep_3_7 : Disjoint (interior t3.carrier) (interior t7.carrier) :=
  disj_of_line t3 t7 (S3/6) (1/2) (S3/2) (1/2) (Or.inl (by intro h; linarith [hlo]))
    (by intro k; rw [t3]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])
    (by intro k; rw [t7]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])

theorem sep_4_5 : Disjoint (interior t4.carrier) (interior t5.carrier) :=
  disj_of_line t4 t5 0 1 (S3/2) (1/2) (Or.inl (by intro h; linarith [hlo]))
    (by intro k; rw [t4]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])
    (by intro k; rw [t5]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])

theorem sep_4_6 : Disjoint (interior t4.carrier) (interior t6.carrier) :=
  disj_of_line t4 t6 0 1 (S3/2) (1/2) (Or.inl (by intro h; linarith [hlo]))
    (by intro k; rw [t4]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])
    (by intro k; rw [t6]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])

theorem sep_4_7 : Disjoint (interior t4.carrier) (interior t7.carrier) :=
  disj_of_line t4 t7 0 1 (S3/2) (1/2) (Or.inl (by intro h; linarith [hlo]))
    (by intro k; rw [t4]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])
    (by intro k; rw [t7]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])

theorem sep_5_6 : Disjoint (interior t5.carrier) (interior t6.carrier) :=
  disj_of_line t5 t6 S3 0 (5*S3/6) (1/2) (Or.inl (by intro h; linarith [hlo]))
    (by intro k; rw [t5]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])
    (by intro k; rw [t6]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])

theorem sep_5_7 : Disjoint (interior t5.carrier) (interior t7.carrier) :=
  disj_of_line t5 t7 (5*S3/6) (1/2) S3 1 (Or.inl (by intro h; linarith [hlo]))
    (by intro k; rw [t5]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])
    (by intro k; rw [t7]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])

theorem sep_6_7 : Disjoint (interior t6.carrier) (interior t7.carrier) :=
  disj_of_line t6 t7 (S3/2) (1/2) (5*S3/6) (1/2) (Or.inl (by intro h; linarith [hlo]))
    (by intro k; rw [t6]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])
    (by intro k; rw [t7]; fin_cases k <;> simp [mkTri_pts, lineFun_apply, mkPt_zero, mkPt_one] <;> nlinarith [hs2, hlo, hhi])

noncomputable def tl : Fin 8 → Tri := ![t0, t1, t2, t3, t4, t5, t6, t7]

theorem hspos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

theorem hsubTl : ∀ i k, (tl i).pts k ∈ Rect S3 1 := by
  intro i; fin_cases i
  exacts [v0, v1, v2, v3, v4, v5, v6, v7]

theorem keyTl : ∀ i j : Fin 8, i < j → Disjoint (interior (tl i).carrier) (interior (tl j).carrier) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd hij (by decide)
  · exact sep_0_1
  · exact sep_0_2
  · exact sep_0_3
  · exact sep_0_4
  · exact sep_0_5
  · exact sep_0_6
  · exact sep_0_7
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact sep_1_2
  · exact sep_1_3
  · exact sep_1_4
  · exact sep_1_5
  · exact sep_1_6
  · exact sep_1_7
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact sep_2_3
  · exact sep_2_4
  · exact sep_2_5
  · exact sep_2_6
  · exact sep_2_7
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact sep_3_4
  · exact sep_3_5
  · exact sep_3_6
  · exact sep_3_7
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact sep_4_5
  · exact sep_4_6
  · exact sep_4_7
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact sep_5_6
  · exact sep_5_7
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact sep_6_7
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)

theorem hdisjTl : Pairwise fun i j => Disjoint (interior (tl i).carrier) (interior (tl j).carrier) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact keyTl i j h
  · exact (keyTl j i h).symm

theorem hdetTl : ∑ i, |Erdos634.AreaDet.detTri (tl i)| = 2 * (S3 * 1) := by
  rw [Fin.sum_univ_eight]
  show |Erdos634.AreaDet.detTri t0| + |Erdos634.AreaDet.detTri t1| + |Erdos634.AreaDet.detTri t2| +
    |Erdos634.AreaDet.detTri t3| + |Erdos634.AreaDet.detTri t4| + |Erdos634.AreaDet.detTri t5| +
    |Erdos634.AreaDet.detTri t6| + |Erdos634.AreaDet.detTri t7| = _
  rw [ad0, ad1, ad2, ad3, ad4, ad5, ad6, ad7]
  ring

theorem covTl : (⋃ i, (tl i).carrier) = Rect S3 1 :=
  rect_covers S3 1 hspos one_pos tl hsubTl hdisjTl hdetTl

noncomputable def witRD : Erdos634.RegionDissection.RegionDissection 8 where
  region := Rect S3 1
  tile := tl
  covers := covTl
  interiors_disjoint := hdisjTl

theorem sim_a2 (T : Tri) (h : T.angleAt 0 = Real.pi / 6 ∧ T.angleAt 1 = Real.pi / 6 ∧ T.angleAt 2 = 2 * Real.pi / 3) :
    ∃ τ : Equiv.Perm (Fin 3), ∀ k, Erdos634.TilePlacement.angleAt T k = Erdos634.TilePlacement.angleAt t0 (τ k) := by
  obtain ⟨m0, m1, m2⟩ := an0
  refine ⟨Equiv.refl _, fun k => ?_⟩
  fin_cases k
  · exact h.1.trans m0.symm
  · exact h.2.1.trans m1.symm
  · exact h.2.2.trans m2.symm

theorem sim_a1 (T : Tri) (h : T.angleAt 0 = Real.pi / 6 ∧ T.angleAt 1 = 2 * Real.pi / 3 ∧ T.angleAt 2 = Real.pi / 6) :
    ∃ τ : Equiv.Perm (Fin 3), ∀ k, Erdos634.TilePlacement.angleAt T k = Erdos634.TilePlacement.angleAt t0 (τ k) := by
  obtain ⟨m0, m1, m2⟩ := an0
  have s0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  have s1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
  have s2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
  refine ⟨Equiv.swap 1 2, fun k => ?_⟩
  fin_cases k
  · show T.angleAt 0 = t0.angleAt (Equiv.swap (1 : Fin 3) 2 0)
    rw [s0]; exact h.1.trans m0.symm
  · show T.angleAt 1 = t0.angleAt (Equiv.swap (1 : Fin 3) 2 1)
    rw [s1]; exact h.2.1.trans m2.symm
  · show T.angleAt 2 = t0.angleAt (Equiv.swap (1 : Fin 3) 2 2)
    rw [s2]; exact h.2.2.trans m1.symm

noncomputable def witSim : Erdos634.Laczkovich.L23Y.SimilarRegionDissection 8 where
  toRegionDissection := witRD
  model := t0
  tiles_similar := by
    intro i; fin_cases i
    exacts [sim_a2 _ an0, sim_a2 _ an1, sim_a2 _ an2, sim_a1 _ an3, sim_a1 _ an4, sim_a2 _ an5, sim_a1 _ an6, sim_a1 _ an7]

theorem witSim_region : witSim.region = Erdos634.Draft.LaczFormal.Thm21.pgramSet 0 (mkPt S3 0) (mkPt 0 1) :=
  Erdos634.Laczkovich.L1990Z.Rect_eq_pgram S3 1 hspos one_pos

theorem witSim_no_right : ¬ ∃ l, Erdos634.TilePlacement.angleAt witSim.model l = Real.pi / 2 := by
  rintro ⟨l, hl⟩
  obtain ⟨m0, m1, m2⟩ := an0
  have hpi := Real.pi_pos
  fin_cases l
  · have : Real.pi / 6 = Real.pi / 2 := m0.symm.trans hl
    linarith
  · have : Real.pi / 6 = Real.pi / 2 := m1.symm.trans hl
    linarith
  · have : 2 * Real.pi / 3 = Real.pi / 2 := m2.symm.trans hl
    linarith

/-- **Non-vacuity, triple (pi/6, pi/6, 2pi/3).**  `thm23_similar` applied to the genuine 8-tile dissection of the
`sqrt 3 x 1` rectangle (`pgramSet`), with the right-angle branch excluded, returns the `T4pi` branch. -/
theorem witA_T4pi : ∃ σ : Equiv.Perm (Fin 3), Erdos634.Laczkovich.L23V.T4pi
    (Erdos634.TilePlacement.angleAt witSim.model (σ 0)) (Erdos634.TilePlacement.angleAt witSim.model (σ 1))
    (Erdos634.TilePlacement.angleAt witSim.model (σ 2)) := by
  have hu : (mkPt S3 0 : Plane) ≠ 0 := by
    intro h; have := congrArg (fun p : Plane => p 0) h; simp [mkPt_zero] at this
  have hw : (mkPt 0 1 : Plane) ≠ 0 := by
    intro h; have := congrArg (fun p : Plane => p 1) h; simp [mkPt_one] at this
  rcases Erdos634.Laczkovich.L23ZA.thm23_similar witSim 0 (mkPt S3 0) (mkPt 0 1) hu hw
    (by simp [mkPt_zero, mkPt_one]) witSim_region with h | h
  · exact absurd h witSim_no_right
  · exact h

/-- The triple is also checked directly: the model's angles are `(pi/6, pi/6, 2pi/3)`. -/
theorem witA_triple : Erdos634.Laczkovich.L23V.T4pi
    (Erdos634.TilePlacement.angleAt witSim.model 0) (Erdos634.TilePlacement.angleAt witSim.model 1)
    (Erdos634.TilePlacement.angleAt witSim.model 2) := by
  obtain ⟨m0, m1, m2⟩ := an0
  exact Or.inr (Or.inr (Or.inl ⟨m0, m1, m2⟩))

end Erdos634.Laczkovich.L23WitA

#print axioms Erdos634.Laczkovich.L23WitA.witA_T4pi
#print axioms Erdos634.Laczkovich.L23WitA.witA_triple
