-- Draft/LaczFormalDCG19Ear13.lean -- the parity results of Ear8-Ear11 for bare vertex loops `f : Fin n → Plane` (they never used the simplicity fields): `parF_const_seg`, `parF_left`,
--   `parF_zero_near`, `parF_zero_openTri`.  Needed because the cut polygon (ear removed, chord added) is only known to be a loop until simplicity of the cut is proved.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear12
import Erdos634.Draft.LaczFormalDCG19Ear11

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4

namespace Erdos634.Draft.LaczFormal4E

noncomputable def bndF {n : ℕ} [NeZero n] (f : Fin n → Plane) : Set Plane := ⋃ i, segment ℝ (f i) (f (i + 1))

theorem parF_seg {n : ℕ} [NeZero n] (f : Fin n → Plane) (x y : Plane) (hxy : x 1 ≤ y 1)
    (hsep : ∀ i : Fin n, SepE (toP (f i)) (toP (f (i + 1))) (toP x) (toP y)) : parF f x = parF f y := by
  have := par_seg_aux f x y hxy hsep
  unfold parF
  generalize (∑ i : Fin n, crossc (f i) (f (i + 1)) x) = a at this ⊢
  generalize (∑ i : Fin n, crossc (f i) (f (i + 1)) y) = b at this ⊢
  revert a b; decide

theorem parF_const_seg_aux {n : ℕ} [NeZero n] (f : Fin n → Plane) (x y : Plane) (hxy : x 1 ≤ y 1)
    (h : ∀ z ∈ segment ℝ x y, z ∉ (bndF f)) : parF f x = parF f y := by
  refine parF_seg f x y hxy (fun i => sepE_of_not_inter _ _ _ _ hxy ?_)
  rintro ⟨t, s, t0, t1, s0, s1, e0, e1⟩
  apply h (x + t • (y - x))
  · rw [segment_eq_image']; exact ⟨t, ⟨t0, t1⟩, rfl⟩
  · refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    have : x + t • (y - x) = f i + s • (f (i + 1) - f i) := by
      ext j; fin_cases j
      · simpa [toP] using e0
      · simpa [toP] using e1
    rw [this, segment_eq_image']; exact ⟨s, ⟨s0, s1⟩, rfl⟩

/-- Parity is constant along any segment missing the boundary. -/
theorem parF_const_seg {n : ℕ} [NeZero n] (f : Fin n → Plane) (x y : Plane)
    (h : ∀ z ∈ segment ℝ x y, z ∉ (bndF f)) : parF f x = parF f y := by
  rcases le_total (x 1) (y 1) with hxy | hxy
  · exact parF_const_seg_aux f x y hxy h
  · exact (parF_const_seg_aux f y x hxy (by rwa [segment_symm])).symm

theorem parF_left {n : ℕ} [NeZero n] (f : Fin n → Plane) (x : Plane) (hx : ∀ i, x 0 < f i 0) : parF f x = 0 := by
  unfold parF
  rw [Finset.sum_congr rfl (fun i _ => crossc_left (f i) (f (i + 1)) x (hx i) (hx (i + 1))), Finset.sum_add_distrib]
  have hs : ∑ i : Fin n, (if f (i + 1) 1 ≤ x 1 then (1 : ZMod 2) else 0) = ∑ i : Fin n, (if f i 1 ≤ x 1 then (1 : ZMod 2) else 0) :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun i => rfl)
  rw [hs]
  generalize ∑ i : Fin n, (if f i 1 ≤ x 1 then (1 : ZMod 2) else 0) = s
  revert s; decide

theorem isCompact_bndF {n : ℕ} [NeZero n] (f : Fin n → Plane) : IsCompact (bndF f) := by
  unfold bndF
  exact isCompact_iUnion (fun i => isCompact_seg _ _)

theorem bndF_nonempty {n : ℕ} [NeZero n] (f : Fin n → Plane) : (bndF f).Nonempty :=
  ⟨f 0, Set.mem_iUnion.mpr ⟨0, left_mem_segment ℝ _ _⟩⟩

theorem parF_zero_near {n : ℕ} [NeZero n] (f : Fin n → Plane) (v : Plane) (hv : v ∉ (bndF f))
    (hl : ∀ q ∈ (bndF f), v 0 ≤ q 0) : ∃ δ : ℝ, 0 < δ ∧ ∀ z : Plane, dist z v < δ → parF f z = 0 := by
  have hpos : 0 < Metric.infDist v (bndF f) :=
    ((isCompact_bndF f).isClosed.notMem_iff_infDist_pos (bndF_nonempty f)).mp hv
  refine ⟨Metric.infDist v (bndF f), hpos, fun z hz => ?_⟩
  -- a point far to the left of everything, at the height of z
  obtain ⟨m, hm⟩ : ∃ m : ℝ, ∀ i, m < f i 0 ∧ m < z 0 := by
    refine ⟨-(∑ i, |f i 0|) - |z 0| - 1, fun i => ⟨?_, ?_⟩⟩
    · have h1 : |f i 0| ≤ ∑ i, |f i 0| := Finset.single_le_sum (f := fun i => |f i 0|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
      have := neg_abs_le (f i 0)
      have := abs_nonneg (z 0)
      linarith
    · have := neg_abs_le (z 0)
      have : 0 ≤ ∑ i, |f i 0| := Finset.sum_nonneg (fun j _ => abs_nonneg _)
      linarith
  set z' : Plane := !₂[m, z 1] with hz'
  have hz'0 : z' 0 = m := by simp [hz']
  have hz'1 : z' 1 = z 1 := by simp [hz']
  have hnb : ∀ q ∈ segment ℝ z' z, q ∉ (bndF f) := by
    intro q hq hqB
    rw [segment_eq_image'] at hq
    obtain ⟨θ, ⟨t0, t1⟩, rfl⟩ := hq
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hz'0, hz'1] at hqB
    have hq0 := hl _ hqB
    have hdv : Metric.infDist v (bndF f) ≤ dist v (z' + θ • (z - z')) := Metric.infDist_le_dist_of_mem hqB
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hz'0, hz'1] at hq0
    have hzm := (hm 0).2
    have e1 : (z' + θ • (z - z')) 0 = m + θ * (z 0 - m) := by simp [hz'0]
    have e2 : (z' + θ • (z - z')) 1 = z 1 := by simp [hz'1]
    have key : dist v (z' + θ • (z - z')) ≤ dist v z := by
      rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
      apply Real.sqrt_le_sqrt
      simp only [Fin.sum_univ_two, e1, e2]
      have h1 : v 0 ≤ m + θ * (z 0 - m) := hq0
      have h2 : m + θ * (z 0 - m) ≤ z 0 := by nlinarith
      simp only [Real.dist_eq, sq_abs]
      nlinarith
    rw [dist_comm v z] at key
    linarith
  have hA := parF_const_seg f z' z hnb
  rw [← hA]
  exact parF_left f z' (fun i => by rw [hz'0]; exact (hm i).1)

theorem parF_zero_openTri {n : ℕ} [NeZero n] (f : Fin n → Plane) (u v w : Plane) (hA : 0 < oriP u v w)
    (hv : v ∉ (bndF f)) (hl : ∀ q ∈ (bndF f), v 0 ≤ q 0) (hdis : ∀ q ∈ (bndF f), q ∉ openTri u v w) :
    ∀ x ∈ openTri u v w, parF f x = 0 := by
  obtain ⟨δ, hδ, hz⟩ := parF_zero_near f v hv hl
  obtain ⟨z, hzT, hzd⟩ := openTri_near u v w hA δ hδ
  intro x hx
  have : parF f x = parF f z := by
    apply parF_const_seg
    intro q hq hqB
    rw [segment_eq_image'] at hq
    obtain ⟨t, ⟨t0, t1⟩, rfl⟩ := hq
    exact hdis _ hqB (openTri_seg u v w x z hx hzT t t0 t1)
  rw [this]; exact hz z hzd


end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.parF_zero_openTri
