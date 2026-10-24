import Erdos634.Draft.BeesonL83H
import Erdos634.Draft.BeesonL71M

/-!
# Beeson 1206.1974 v7, Lemma 7.5 (i) / BM-L75, STEP R2a: spokes strictly inside a half-fan have positive cross product with the first spoke

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.1), Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

`fan_crs_pos`: if the widths of the sectors at positions `a, ..., a+r` of an interior fan add to `pi` and `j < r`, then `0 < crs (fanP a) (fanQ (a+j))`: the spoke after
position `j` points strictly to the left of the first spoke (the cumulative angle lies in `(0, pi)`).  `crs_scale_left`: positive reparametrisation of the first vector.
-/

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.BeesonFan

namespace Erdos634.Draft.BeesonL84

variable {N : ℕ}

theorem crs_pos_of_wd {p q : V2} (h0 : 0 < wd p q) (h1 : wd p q < Real.pi) : 0 < crs p q := by
  unfold wd at h0 h1
  set z : ℂ := ⟨dt p q, crs p q⟩ with hz
  have hs : 0 < Real.sin (Complex.arg z) := Real.sin_pos_of_pos_of_lt_pi h0 h1
  rw [Complex.sin_arg] at hs
  have him : 0 < z.im := by
    by_contra hneg
    push Not at hneg
    have : z.im / ‖z‖ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hneg (norm_nonneg _)
    linarith
  simpa [hz] using him

theorem crs_scale_left {p u q : V2} (hpu : Par p u) (hpq : 0 < crs p q) : 0 < crs u q := by
  obtain ⟨h1, h2⟩ := hpu
  have hid : nsq p * crs u q = dt p u * crs p q - crs p u * dt p q := by
    unfold nsq crs dt; ring
  have hp : 0 < nsq p := by
    by_contra hh
    push Not at hh
    have : p.1 = 0 ∧ p.2 = 0 := by unfold nsq at hh; constructor <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    unfold crs at hpq; rw [this.1, this.2] at hpq; simp at hpq
  rw [h1, zero_mul, sub_zero] at hid
  have : 0 < nsq p * crs u q := by rw [hid]; exact mul_pos h2 hpq
  exact pos_of_mul_pos_right this hp.le

theorem fan_crs_pos {D : Dissection N} {V : Plane} (F : ExtFan D V Empty) (a r j : ℕ) (hj : j < r)
    (hsum : ∑ i ∈ Finset.range (r + 1), fanW F (a + i) = Real.pi) : 0 < crs (fanP F a) (fanQ F (a + j)) := by
  have hch := fan_angle_chain F a j
  set S : ℝ := ∑ i ∈ Finset.range (j + 1), fanW F (a + i) with hS
  have hSpos : 0 < S := Finset.sum_pos (fun i _ => fanW_pos F _) ⟨0, by simp⟩
  have hSlt : S < Real.pi := by
    have hsub : Finset.range (j + 2) ⊆ Finset.range (r + 1) := Finset.range_subset_range.mpr (by omega)
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => fanW F (a + i)) hsub (fun i _ _ => (fanW_pos F _).le)
    rw [hsum, Finset.sum_range_succ] at h1
    have := fanW_pos F (a + (j + 1))
    linarith
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hch
  have hpi0 := Real.pi_pos
  have hle := wd_le_pi (fanP F a) (fanQ F (a + j))
  have hlo : -Real.pi < wd (fanP F a) (fanQ F (a + j)) := Complex.neg_pi_lt_arg _
  have hk1 : (k : ℝ) < 1 := by by_contra h; rw [not_lt] at h; nlinarith
  have hk2 : (-1 : ℝ) < k := by by_contra h; rw [not_lt] at h; nlinarith
  have hk0 : k = 0 := by
    have a1 : k < 1 := by exact_mod_cast hk1
    have a2 : -1 < k := by exact_mod_cast hk2
    omega
  subst hk0
  simp at hk
  have hw : wd (fanP F a) (fanQ F (a + j)) = S := by linarith
  exact crs_pos_of_wd (by rw [hw]; exact hSpos) (by rw [hw]; exact hSlt)

end Erdos634.Draft.BeesonL84

#print axioms Erdos634.Draft.BeesonL84.fan_crs_pos
#print axioms Erdos634.Draft.BeesonL84.crs_scale_left
