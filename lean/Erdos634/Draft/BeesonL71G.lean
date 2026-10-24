import Erdos634.Draft.BeesonL71F

/-!
# Beeson 1206.1974 v7, Lemma 7.1, chunk G: the half-fan between two opposite spokes has angle sum exactly `pi`

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.1: "tiles Delta_1..Delta_k with vertices at Q ... Delta_k has an edge extending PQ"),
Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

For an interior fan `F : ExtFan D V Empty` (all sectors are tiles) and tiles `s`, `t` with `F.p s` positively parallel to `u` and `F.q t` positively
parallel to `-u`, there are positions `a <= a + r < a + C` (`C` the number of sectors) with `F.e a = inl s`, `F.e (a+r) = inl t` and
`sum_{i <= r} fanW F (a+i) = pi`.  (The sectors counterclockwise from the `u`-spoke of `s` ... the printed `Delta_1, ..., Delta_k`.)
-/

open scoped Classical

namespace Erdos634.Draft.BeesonL71

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.BeesonFan

variable {N : ℕ}

theorem half_fan (D : Dissection N) {V : Plane} (F : ExtFan D V Empty) (s t : AtV D V) {u : V2}
    (hs : Par (F.p s) u) (ht : Par (F.q t) (-u.1, -u.2)) :
    ∃ a r : ℕ, F.e a = Sum.inl s ∧ F.e (a + r) = Sum.inl t ∧ r + 1 ≤ Fintype.card (AtV D V ⊕ Empty) ∧
      ∑ i ∈ Finset.range (r + 1), fanW F (a + i) = Real.pi := by
  set C := Fintype.card (AtV D V ⊕ Empty) with hC
  obtain ⟨a0, ha0, hea0⟩ := F.hsurj (Sum.inl s)
  obtain ⟨b0, hb0, heb0⟩ := F.hsurj (Sum.inl t)
  have hCpos : 0 < C := lt_of_le_of_lt (Nat.zero_le _) ha0
  have hperiod : ∀ n, F.e (n + C) = F.e n := F.hper
  have hperk : ∀ k n, F.e (n + k * C) = F.e n := by
    intro k; induction k with
    | zero => intro n; simp
    | succ k ih => intro n; rw [Nat.succ_mul, ← add_assoc, hperiod, ih]
  -- representative b with a0 <= b < a0 + C
  obtain ⟨b, hb1, hb2, heb⟩ : ∃ b, a0 ≤ b ∧ b < a0 + C ∧ F.e b = Sum.inl t := by
    by_cases h : a0 ≤ b0
    · exact ⟨b0, h, by omega, heb0⟩
    · exact ⟨b0 + C, by omega, by omega, by rw [hperiod]; exact heb0⟩
  obtain ⟨r, rfl⟩ : ∃ r, b = a0 + r := ⟨b - a0, by omega⟩
  refine ⟨a0, r, hea0, heb, by omega, ?_⟩
  -- the weight function and the bound
  set w : AtV D V ⊕ Empty → ℝ := fun o => wd (Sum.elim F.p F.pe o) (Sum.elim F.q F.qe o) with hw
  have hwfan : ∀ n, fanW F n = w (F.e n) := fun n => rfl
  have hwpos : ∀ o, 0 < w o := fun o => by
    rcases o with s' | j
    · exact wd_pos (F.hok s')
    · exact j.elim
  have htot : ∑ o, w o = 2 * Real.pi := by
    rw [Fintype.sum_sum_type]
    simpa [hw] using F.hsum
  have hmod : ∀ n, F.e n = F.e (n % C) := by
    intro n
    have : n = n % C + (n / C) * C := by rw [mul_comm]; exact (Nat.mod_add_div n C).symm
    conv_lhs => rw [this]
    exact hperk _ _
  have hinjr : Set.InjOn (fun i => F.e (a0 + i)) (Set.Iio (r + 1)) := by
    intro i hi j hj hij
    simp only [Set.mem_Iio] at hi hj
    simp only at hij
    rw [hmod (a0 + i), hmod (a0 + j)] at hij
    have hi1 : (a0 + i) % C < C := Nat.mod_lt _ hCpos
    have hj1 : (a0 + j) % C < C := Nat.mod_lt _ hCpos
    have := F.hinj (Set.mem_Iio.mpr hi1) (Set.mem_Iio.mpr hj1) hij
    -- residues equal and |i - j| < C
    have h2 : (a0 + i) % C = (a0 + j) % C := this
    have h3 : i < C := by omega
    have h4 : j < C := by omega
    rcases lt_trichotomy i j with h | h | h
    · exfalso
      have := (Nat.modEq_iff_dvd' (by omega : a0 + i ≤ a0 + j)).mp h2
      have hd : (j - i) < C := by omega
      have : C ∣ (a0 + j - (a0 + i)) := this
      have h5 : a0 + j - (a0 + i) = j - i := by omega
      rw [h5] at this
      exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
    · exact h
    · exfalso
      have := (Nat.modEq_iff_dvd' (by omega : a0 + j ≤ a0 + i)).mp h2.symm
      have : C ∣ (a0 + i - (a0 + j)) := this
      have h5 : a0 + i - (a0 + j) = i - j := by omega
      rw [h5] at this
      exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
  have hle : ∑ i ∈ Finset.range (r + 1), fanW F (a0 + i) ≤ 2 * Real.pi := by
    have : ∑ i ∈ Finset.range (r + 1), fanW F (a0 + i) =
        ∑ o ∈ (Finset.range (r + 1)).image (fun i => F.e (a0 + i)), w o := by
      rw [Finset.sum_image (fun i hi j hj hij => hinjr (Set.mem_Iio.mpr (Finset.mem_range.mp hi)) (Set.mem_Iio.mpr (Finset.mem_range.mp hj)) hij)]
      exact Finset.sum_congr rfl fun i _ => hwfan _
    rw [this, ← htot]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun o _ _ => (hwpos o).le)
  have hpos : 0 < ∑ i ∈ Finset.range (r + 1), fanW F (a0 + i) :=
    Finset.sum_pos (fun i _ => fanW_pos F _) ⟨0, by simp⟩
  -- the angle between the two spokes
  have hP : fanP F a0 = F.p s := by unfold fanP; rw [hea0]; rfl
  have hQ : fanQ F (a0 + r) = F.q t := by unfold fanQ; rw [heb]; rfl
  obtain ⟨h1, h2⟩ := opposite_of_par hs ht
  have hpi : wd (fanP F a0) (fanQ F (a0 + r)) = Real.pi := by
    rw [hP, hQ]; exact wd_opposite h1 h2
  have hch := fan_angle_chain F a0 r
  rw [hpi] at hch
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hch
  have hpi0 := Real.pi_pos
  have hk1 : (k : ℝ) < 1 := by
    by_contra h; rw [not_lt] at h
    nlinarith
  have hk2 : (-1 : ℝ) < k := by
    by_contra h; rw [not_lt] at h
    nlinarith
  have : k = 0 := by
    have a1 : k < 1 := by exact_mod_cast hk1
    have a2 : -1 < k := by exact_mod_cast hk2
    omega
  subst this
  simp at hk
  linarith

end Erdos634.Draft.BeesonL71

#print axioms Erdos634.Draft.BeesonL71.half_fan
