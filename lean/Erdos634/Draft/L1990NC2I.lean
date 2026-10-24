import Mathlib
import Erdos634.Draft.L1990NC2H

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 1 -- non-convex part NC2-I: `PolyHyp` holds for the L-hexagon dissection `DL`

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorem 1; DCG 19 (1998)), Beeson-Zhang.
-/

namespace Erdos634.Laczkovich.L1990NC2

open Set Erdos634.Geometry Erdos634.CertCoord Erdos634.RegionDissection
open Erdos634.Draft.LaczFormal4E Erdos634.Draft.LaczFormal4

theorem Pv0 : Pv 0 = mkPt 0 0 := by simp [Pv]
theorem Pv1 : Pv 1 = mkPt 2 0 := by simp [Pv]
theorem Pv2 : Pv 2 = mkPt 2 1 := by simp [Pv]
theorem Pv3 : Pv 3 = mkPt 1 1 := by simp [Pv]
theorem Pv4 : Pv 4 = mkPt 1 2 := by simp [Pv]
theorem Pv5 : Pv 5 = mkPt 0 2 := by simp [Pv]
theorem Qv0 : Qv 0 = mkPt 2 0 := by simp [Qv]
theorem Qv1 : Qv 1 = mkPt 2 1 := by simp [Qv]
theorem Qv2 : Qv 2 = mkPt 1 1 := by simp [Qv]
theorem Qv3 : Qv 3 = mkPt 1 2 := by simp [Qv]
theorem Qv4 : Qv 4 = mkPt 0 2 := by simp [Qv]
theorem Qv5 : Qv 5 = mkPt 0 0 := by simp [Qv]

theorem meet_hex (i j : Fin 6) (z : Plane) (hij : i ≠ j) (hzi : z ∈ segment ℝ (Pv i) (Qv i))
    (hzj : z ∈ segment ℝ (Pv j) (Qv j)) : z = Pv i ∨ z = Qv i := by
  obtain ⟨t, ht0, ht1, hzt⟩ := seg_ptwise hzi
  obtain ⟨s, hs0, hs1, hzs⟩ := seg_ptwise hzj
  have hx := congrArg (fun p : Plane => p 0) (hzt.symm.trans hzs)
  have hy := congrArg (fun p : Plane => p 1) (hzt.symm.trans hzs)
  simp only [mkPt_zero, mkPt_one] at hx hy
  rcases ht0.eq_or_lt with h | h
  · left; rw [hzt, ← h]
    conv_rhs => rw [← mkPt_eta (Pv i)]
    simp
  rcases ht1.eq_or_lt with h' | h'
  · right; rw [hzt, h']
    conv_rhs => rw [← mkPt_eta (Qv i)]
    simp
  exfalso
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | ((simp [Pv, Qv] at hx hy) <;> (try rcases hx with hx | hx) <;> (try rcases hy with hy | hy) <;> linarith)

theorem hex_open1 : IsOpen {p : Plane | 0 < p 0 ∧ p 0 < 2 ∧ 0 < p 1 ∧ p 1 < 1} := by
  have c0 : Continuous fun p : Plane => p 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
  have c1 : Continuous fun p : Plane => p 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
  exact (isOpen_lt continuous_const c0).inter ((isOpen_lt c0 continuous_const).inter
    ((isOpen_lt continuous_const c1).inter (isOpen_lt c1 continuous_const)))

theorem hex_open2 : IsOpen {p : Plane | 0 < p 0 ∧ p 0 < 1 ∧ 1 < p 1 ∧ p 1 < 2} := by
  have c0 : Continuous fun p : Plane => p 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
  have c1 : Continuous fun p : Plane => p 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
  exact (isOpen_lt continuous_const c0).inter ((isOpen_lt c0 continuous_const).inter
    ((isOpen_lt continuous_const c1).inter (isOpen_lt c1 continuous_const)))

theorem hex_open3 : IsOpen {p : Plane | 0 < p 0 ∧ p 0 < 1 ∧ 0 < p 1 ∧ p 1 < 2} := by
  have c0 : Continuous fun p : Plane => p 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
  have c1 : Continuous fun p : Plane => p 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
  exact (isOpen_lt continuous_const c0).inter ((isOpen_lt c0 continuous_const).inter
    ((isOpen_lt continuous_const c1).inter (isOpen_lt c1 continuous_const)))

theorem E0 {x y : ℝ} (h1 : 0 ≤ x) (h2 : x ≤ 2) (hy : y = 0) : ∃ i : Fin 6, mkPt x y ∈ segment ℝ (Pv i) (Qv i) :=
  ⟨0, by rw [Pv0, Qv0]; exact mem_seg_mk (t := x / 2) (by linarith) (by linarith) (by ring) (by simp [hy])⟩
theorem E1 {x y : ℝ} (h1 : 0 ≤ y) (h2 : y ≤ 1) (hx : x = 2) : ∃ i : Fin 6, mkPt x y ∈ segment ℝ (Pv i) (Qv i) :=
  ⟨1, by rw [Pv1, Qv1]; exact mem_seg_mk (t := y) h1 h2 (by simp [hx]) (by ring)⟩
theorem E2 {x y : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 2) (hy : y = 1) : ∃ i : Fin 6, mkPt x y ∈ segment ℝ (Pv i) (Qv i) :=
  ⟨2, by rw [Pv2, Qv2]; exact mem_seg_mk (t := 2 - x) (by linarith) (by linarith) (by ring) (by simp [hy])⟩
theorem E3 {x y : ℝ} (h1 : 1 ≤ y) (h2 : y ≤ 2) (hx : x = 1) : ∃ i : Fin 6, mkPt x y ∈ segment ℝ (Pv i) (Qv i) :=
  ⟨3, by rw [Pv3, Qv3]; exact mem_seg_mk (t := y - 1) (by linarith) (by linarith) (by simp [hx]) (by ring)⟩
theorem E4 {x y : ℝ} (h1 : 0 ≤ x) (h2 : x ≤ 1) (hy : y = 2) : ∃ i : Fin 6, mkPt x y ∈ segment ℝ (Pv i) (Qv i) :=
  ⟨4, by rw [Pv4, Qv4]; exact mem_seg_mk (t := 1 - x) (by linarith) (by linarith) (by ring) (by simp [hy])⟩
theorem E5 {x y : ℝ} (h1 : 0 ≤ y) (h2 : y ≤ 2) (hx : x = 0) : ∃ i : Fin 6, mkPt x y ∈ segment ℝ (Pv i) (Qv i) :=
  ⟨5, by rw [Pv5, Qv5]; exact mem_seg_mk (t := (2 - y) / 2) (by linarith) (by linarith) (by simp [hx]) (by ring)⟩

theorem front_cover {x y : ℝ} (hex : (0 ≤ x ∧ x ≤ 2 ∧ 0 ≤ y ∧ y ≤ 1) ∨ (0 ≤ x ∧ x ≤ 1 ∧ 1 ≤ y ∧ y ≤ 2))
    (n1 : ¬ (0 < x ∧ x < 2 ∧ 0 < y ∧ y < 1)) (n2 : ¬ (0 < x ∧ x < 1 ∧ 1 < y ∧ y < 2))
    (n3 : ¬ (0 < x ∧ x < 1 ∧ 0 < y ∧ y < 2)) : ∃ i : Fin 6, mkPt x y ∈ segment ℝ (Pv i) (Qv i) := by
  rcases hex with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
  · by_cases hx0 : x = 0
    · exact E5 (by linarith) (by linarith) hx0
    by_cases hy0 : y = 0
    · exact E0 a b hy0
    by_cases hx2 : x = 2
    · exact E1 c d hx2
    by_cases hy1 : y = 1
    · by_cases hx1 : 1 ≤ x
      · exact E2 hx1 b hy1
      · exfalso; apply n3
        refine ⟨lt_of_le_of_ne a (Ne.symm hx0), by linarith, lt_of_le_of_ne c (Ne.symm hy0), by linarith⟩
    · exfalso; apply n1
      exact ⟨lt_of_le_of_ne a (Ne.symm hx0), lt_of_le_of_ne b hx2, lt_of_le_of_ne c (Ne.symm hy0), lt_of_le_of_ne d hy1⟩
  · by_cases hx0 : x = 0
    · exact E5 (by linarith) (by linarith) hx0
    by_cases hy2 : y = 2
    · exact E4 a b hy2
    by_cases hx1 : x = 1
    · exact E3 c d hx1
    by_cases hy1 : y = 1
    · exfalso; apply n3
      exact ⟨lt_of_le_of_ne a (Ne.symm hx0), lt_of_le_of_ne b hx1, by linarith, by linarith⟩
    · exfalso; apply n2
      exact ⟨lt_of_le_of_ne a (Ne.symm hx0), lt_of_le_of_ne b hx1, lt_of_le_of_ne c (Ne.symm hy1), lt_of_le_of_ne d hy2⟩

theorem hexSet_closed : IsClosed hexSet := by
  rw [← DL_region_eq_hexSet]
  exact Erdos634.Laczkovich.L1990T1D.region_isClosed_gen DL.toRegionDissection

theorem front_hex : frontier hexSet ⊆ ⋃ i : Fin 6, segment ℝ (Pv i) (Qv i) := by
  intro p hp
  have hpH : p ∈ hexSet := hexSet_closed.closure_eq ▸ hp.1
  have hni : p ∉ interior hexSet := hp.2
  have sub1 : {p : Plane | 0 < p 0 ∧ p 0 < 2 ∧ 0 < p 1 ∧ p 1 < 1} ⊆ hexSet := fun q hq =>
    Or.inl ⟨hq.1.le, hq.2.1.le, hq.2.2.1.le, hq.2.2.2.le⟩
  have sub2 : {p : Plane | 0 < p 0 ∧ p 0 < 1 ∧ 1 < p 1 ∧ p 1 < 2} ⊆ hexSet := fun q hq =>
    Or.inr ⟨hq.1.le, hq.2.1.le, hq.2.2.1.le, hq.2.2.2.le⟩
  have sub3 : {p : Plane | 0 < p 0 ∧ p 0 < 1 ∧ 0 < p 1 ∧ p 1 < 2} ⊆ hexSet := by
    intro q hq
    rcases le_total (q 1) 1 with h | h
    · exact Or.inl ⟨hq.1.le, by linarith [hq.2.1], hq.2.2.1.le, h⟩
    · exact Or.inr ⟨hq.1.le, hq.2.1.le, h, hq.2.2.2.le⟩
  have n1 : ¬ (0 < p 0 ∧ p 0 < 2 ∧ 0 < p 1 ∧ p 1 < 1) := fun h =>
    hni (interior_maximal sub1 hex_open1 h)
  have n2 : ¬ (0 < p 0 ∧ p 0 < 1 ∧ 1 < p 1 ∧ p 1 < 2) := fun h =>
    hni (interior_maximal sub2 hex_open2 h)
  have n3 : ¬ (0 < p 0 ∧ p 0 < 1 ∧ 0 < p 1 ∧ p 1 < 2) := fun h =>
    hni (interior_maximal sub3 hex_open3 h)
  obtain ⟨i, hi⟩ := front_cover hpH n1 n2 n3
  rw [mkPt_eta] at hi
  exact Set.mem_iUnion.2 ⟨i, hi⟩

theorem tile_pt (t k : Fin 3) (a b : ℝ) (hx : xs t k = a) (hy : ys t k = b) :
    (DL.toRegionDissection.tile t).pts k = mkPt a b := by
  show (tiles3 t).pts k = _
  rw [tile_pts, hx, hy]

theorem pre_hex (V : Set Plane) (hV : V.Finite) : IsPreconnected (hexSet \ V) := by
  have c0 : Continuous fun p : Plane => p 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
  have c1 : Continuous fun p : Plane => p 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hK : IsOpen {p : Plane | 0 < p 0 ∧ p 0 < 1 ∧ 0 < p 1 ∧ p 1 < 1} :=
    (isOpen_lt continuous_const c0).inter ((isOpen_lt c0 continuous_const).inter
      ((isOpen_lt continuous_const c1).inter (isOpen_lt c1 continuous_const)))
  refine preconnected_diff_finite_star hK ⟨mkPt (1 / 2) (1 / 2), by simp; norm_num⟩ ?_ ?_ hV
  · intro q hq
    exact Or.inl ⟨hq.1.le, by linarith [hq.2.1], hq.2.2.1.le, hq.2.2.2.le⟩
  · intro k hk x hx z hz
    obtain ⟨t, ht0, ht1, h0, h1⟩ := seg_coords hz
    obtain ⟨k1, k2, k3, k4⟩ := hk
    have p0 := mul_nonneg (sub_nonneg.2 ht1) ht0
    rcases hx with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
    · left
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        nlinarith [mul_nonneg (sub_nonneg.2 ht1) a, mul_nonneg ht0 k1.le, mul_nonneg (sub_nonneg.2 ht1) c,
          mul_nonneg ht0 k3.le, mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 b), mul_nonneg ht0 (sub_nonneg.2 k2.le),
          mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 d), mul_nonneg ht0 (sub_nonneg.2 k4.le)]
    · have e0 : 0 ≤ z 0 := by nlinarith [mul_nonneg (sub_nonneg.2 ht1) a, mul_nonneg ht0 k1.le]
      have e1 : z 0 ≤ 1 := by
        nlinarith [mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 b), mul_nonneg ht0 (sub_nonneg.2 k2.le)]
      have e2 : 0 ≤ z 1 := by nlinarith [mul_nonneg (sub_nonneg.2 ht1) (show (0:ℝ) ≤ x 1 by linarith), mul_nonneg ht0 k3.le]
      have e3 : z 1 ≤ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 d), mul_nonneg ht0 (sub_nonneg.2 (show k 1 ≤ 2 by linarith))]
      rcases le_total (z 1) 1 with hz1 | hz1
      · left; exact ⟨e0, by linarith, e2, hz1⟩
      · right; exact ⟨e0, e1, hz1, e3⟩

end Erdos634.Laczkovich.L1990NC2
