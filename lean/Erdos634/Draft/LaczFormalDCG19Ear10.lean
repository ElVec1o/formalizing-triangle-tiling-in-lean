-- Draft/LaczFormalDCG19Ear10.lean -- STEP B3'' of `thm4_simple_polygon`: `par_zero_near`.  If v is not on the boundary of P and lies weakly left of every boundary point, then par = 0 on a whole ball around v.
--   (Horizontal segment from z to far left misses the boundary: a boundary point q on it has v 0 ≤ q 0 ≤ z 0 and q 1 = z 1, hence dist q v ≤ dist z v < infDist v boundary.)
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear9

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4

namespace Erdos634.Draft.LaczFormal4E

theorem isCompact_seg (a b : Plane) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image']
  exact isCompact_Icc.image (by fun_prop)

theorem isCompact_boundary {n : ℕ} [NeZero n] (P : SimplePoly n) : IsCompact P.boundary := by
  unfold SimplePoly.boundary
  exact isCompact_iUnion (fun i => isCompact_seg _ _)

theorem boundary_nonempty {n : ℕ} [NeZero n] (P : SimplePoly n) : P.boundary.Nonempty :=
  ⟨P.v 0, Set.mem_iUnion.mpr ⟨0, left_mem_segment ℝ _ _⟩⟩

theorem par_zero_near {n : ℕ} [NeZero n] (P : SimplePoly n) (v : Plane) (hv : v ∉ P.boundary)
    (hl : ∀ q ∈ P.boundary, v 0 ≤ q 0) : ∃ δ : ℝ, 0 < δ ∧ ∀ z : Plane, dist z v < δ → P.par z = 0 := by
  have hpos : 0 < Metric.infDist v P.boundary :=
    ((isCompact_boundary P).isClosed.notMem_iff_infDist_pos (boundary_nonempty P)).mp hv
  refine ⟨Metric.infDist v P.boundary, hpos, fun z hz => ?_⟩
  -- a point far to the left of everything, at the height of z
  obtain ⟨m, hm⟩ : ∃ m : ℝ, ∀ i, m < P.v i 0 ∧ m < z 0 := by
    refine ⟨-(∑ i, |P.v i 0|) - |z 0| - 1, fun i => ⟨?_, ?_⟩⟩
    · have h1 : |P.v i 0| ≤ ∑ i, |P.v i 0| := Finset.single_le_sum (f := fun i => |P.v i 0|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
      have := neg_abs_le (P.v i 0)
      have := abs_nonneg (z 0)
      linarith
    · have := neg_abs_le (z 0)
      have : 0 ≤ ∑ i, |P.v i 0| := Finset.sum_nonneg (fun j _ => abs_nonneg _)
      linarith
  set z' : Plane := !₂[m, z 1] with hz'
  have hz'0 : z' 0 = m := by simp [hz']
  have hz'1 : z' 1 = z 1 := by simp [hz']
  have hnb : ∀ q ∈ segment ℝ z' z, q ∉ P.boundary := by
    intro q hq hqB
    rw [segment_eq_image'] at hq
    obtain ⟨θ, ⟨t0, t1⟩, rfl⟩ := hq
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hz'0, hz'1] at hqB
    have hq0 := hl _ hqB
    have hdv : Metric.infDist v P.boundary ≤ dist v (z' + θ • (z - z')) := Metric.infDist_le_dist_of_mem hqB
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
  have hA := par_const_seg P z' z hnb
  rw [← hA]
  exact par_left P z' (fun i => by rw [hz'0]; exact (hm i).1)

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.par_zero_near
