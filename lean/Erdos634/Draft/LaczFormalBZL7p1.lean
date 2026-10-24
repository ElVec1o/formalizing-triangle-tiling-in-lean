-- Draft/LaczFormalBZL7p1.lean -- SHOELACE / FAN-TRIANGULATION area of a strictly convex `ConvPoly` (half-plane carrier).
-- `volume_carrier_shoelace`: volume (P.carrier) = ofReal ((sum_{j<k} cross2 (e_j) (e_k)) / 2), for any `ConvPoly M`.
-- Proof: fan triangles (v_0, v_{i+1}, v_{i+2}) cover the carrier, lie in it, and meet pairwise in null lines.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 48 (2012) Thm 2.1), Beeson-Zhang (arXiv 2604.01314).
import Erdos634.Draft.LaczFormalThm21Loc
import Erdos634.Draft.H1fNG

set_option maxHeartbeats 800000

open scoped Classical Fin.NatCast
open MeasureTheory Erdos634.Geometry Erdos634.AreaDet Erdos634.RegionDissection Erdos634.TilePlacement

namespace Erdos634.Draft.LaczFormal.Thm21

/-- The closed triangle `O, O+u, O+w`. -/
noncomputable def triSet (O u w : Plane) : Set Plane := (fun x : Plane => O + pgMap u w x) '' stdCarrier

theorem mem_triSet (O u w x : Plane) :
    x ∈ triSet O u w ↔ ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1 ∧ x = O + s • u + t • w := by
  unfold triSet
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_stdCarrier_iff] at hy
    exact ⟨y 0, y 1, hy.1, hy.2.1, hy.2.2, by show O + pgMap u w y = _; rw [pgMap_apply, add_assoc]⟩
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    refine ⟨EuclideanSpace.single 0 s + EuclideanSpace.single 1 t, ?_, ?_⟩
    · rw [mem_stdCarrier_iff]; simp [hs, ht, hst]
    · show O + pgMap u w _ = _
      rw [pgMap_apply]; simp [add_assoc]

theorem volume_triSet (O u w : Plane) :
    volume (triSet O u w) = ENNReal.ofReal (|cross2 u w| / 2) := by
  have hpre : triSet O u w = (fun h : Plane => (-O) + h) ⁻¹' (pgMap u w '' stdCarrier) := by
    ext y
    simp only [triSet, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by show pgMap u w x = -O + (O + pgMap u w x); abel⟩
    · rintro ⟨x, hx, hxy⟩
      have hxy' : pgMap u w x = -O + y := hxy
      exact ⟨x, hx, by show O + pgMap u w x = y; rw [hxy']; abel⟩
  rw [hpre, measure_preimage_add, Measure.addHaar_image_linearMap, det_pgMap, volume_stdCarrier_half]
  rw [show (1/2 : ENNReal) = ENNReal.ofReal (1/2) by rw [ENNReal.ofReal_div_of_pos two_pos]; simp,
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1; ring

theorem isCompact_triSet (O u w : Plane) : IsCompact (triSet O u w) := by
  have h : IsCompact stdCarrier := by
    unfold stdCarrier; exact (Set.finite_range _).isCompact_convexHull ℝ
  exact h.image (continuous_const.add (LinearMap.continuous_of_finiteDimensional _))

theorem volume_cross2_zero (u a : Plane) (hu : u ≠ 0) : volume {z : Plane | cross2 u (z - a) = 0} = 0 :=
  Erdos634.H1fNG.volume_cross_zero u a hu

theorem real_decomp (a0 a1 b0 b1 y0 y1 : ℝ) (h : a0 * b1 - a1 * b0 ≠ 0) :
    y0 = -(b0 * y1 - b1 * y0) / (a0 * b1 - a1 * b0) * a0 + (a0 * y1 - a1 * y0) / (a0 * b1 - a1 * b0) * b0 ∧
    y1 = -(b0 * y1 - b1 * y0) / (a0 * b1 - a1 * b0) * a1 + (a0 * y1 - a1 * y0) / (a0 * b1 - a1 * b0) * b1 := by
  constructor <;> (rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h]; ring)

theorem decomp2 (A B y : Plane) (hD : cross2 A B ≠ 0) :
    y = (-(cross2 B y) / cross2 A B) • A + (cross2 A y / cross2 A B) • B := by
  have h := real_decomp (A 0) (A 1) (B 0) (B 1) (y 0) (y 1) hD
  ext j; fin_cases j
  · simpa [cross2] using h.1
  · simpa [cross2] using h.2

section Fan
variable {M : ℕ} [NeZero M] (P : ConvPoly M)

noncomputable def fanV (k : ℕ) : Plane := P.v (k : Fin M)
noncomputable def fanA (k : ℕ) : Plane := fanV P k - fanV P 0
noncomputable def fanE (k : ℕ) : Plane := fanV P (k + 1) - fanV P k
noncomputable def fanT (i : ℕ) : Set Plane := triSet (fanV P 0) (fanA P (i + 1)) (fanA P (i + 1 + 1))

theorem natCast_val_lt {k : ℕ} (hk : k < M) : ((k : Fin M)).val = k := by
  rw [Fin.val_natCast, Nat.mod_eq_of_lt hk]

theorem natCast_ne {k l : ℕ} (hk : k < M) (hl : l < M) (h : k ≠ l) : (k : Fin M) ≠ (l : Fin M) := by
  intro e; apply h
  have := congrArg Fin.val e
  rwa [natCast_val_lt hk, natCast_val_lt hl] at this

theorem vert_nonneg (i j : Fin M) : 0 ≤ cross2 (P.v (i + 1) - P.v i) (P.v j - P.v i) := by
  by_cases h1 : j = i
  · subst h1; simp [cross2]
  by_cases h2 : j = i + 1
  · subst h2; simp only [cross2]; ring_nf; exact le_refl _
  · exact (P.left i j h1 h2).le

theorem fan_cross_succ {k : ℕ} (hk : 1 ≤ k) (hk2 : k + 1 < M) :
    0 < cross2 (fanA P k) (fanA P (k + 1)) := by
  have h1 : (0 : Fin M) ≠ (k : Fin M) := by
    have := natCast_ne (M := M) (k := 0) (l := k) (by omega) (by omega) (by omega)
    simpa using this
  have h2 : (0 : Fin M) ≠ (k : Fin M) + 1 := by
    rw [← Nat.cast_succ]
    have := natCast_ne (M := M) (k := 0) (l := k + 1) (by omega) (by omega) (by omega)
    simpa using this
  have h := P.left (k : Fin M) 0 h1 h2
  have e : cross2 (P.v ((k : Fin M) + 1) - P.v (k : Fin M)) (P.v 0 - P.v (k : Fin M))
      = cross2 (fanA P k) (fanA P (k + 1)) := by
    simp only [fanA, fanV, Nat.cast_succ, Nat.cast_zero, cross2, PiLp.sub_apply]; ring
  rwa [e] at h

theorem fan_cross_one {j : ℕ} (hj : 2 ≤ j) (hjM : j < M) : 0 < cross2 (fanA P 1) (fanA P j) := by
  have h1 : (j : Fin M) ≠ 0 := by
    have := natCast_ne (M := M) (k := j) (l := 0) hjM (by omega) (by omega)
    simpa using this
  have h2 : (j : Fin M) ≠ 0 + 1 := by
    have := natCast_ne (M := M) (k := j) (l := 1) hjM (by omega) (by omega)
    simpa using this
  have h := P.left 0 (j : Fin M) h1 h2
  have e1 : fanA P 1 = P.v (0 + 1) - P.v 0 := by simp [fanA, fanV]
  have e2 : fanA P j = P.v (j : Fin M) - P.v 0 := by simp [fanA, fanV]
  rw [e1, e2]; exact h

theorem fan_cross_lt_aux (a : ℕ) (ha : 2 ≤ a) :
    ∀ d : ℕ, a + 1 + d < M → 0 < cross2 (fanA P a) (fanA P (a + 1 + d)) := by
  intro d
  induction d with
  | zero => intro hb; exact fan_cross_succ P (by omega) (by omega)
  | succ d ih =>
    intro hb
    have ih' := ih (by omega)
    have h1 := fan_cross_succ P (k := a + 1 + d) (by omega) (by omega)
    have hY := fan_cross_one P (j := a + 1 + d) (by omega) (by omega)
    have hZ := fan_cross_one P (j := a + 1 + d + 1) (by omega) (by omega)
    have hX := fan_cross_one P (j := a) ha (by omega)
    have e : a + 1 + (d + 1) = a + 1 + d + 1 := by omega
    rw [e]
    have key : cross2 (fanA P 1) (fanA P (a + 1 + d)) * cross2 (fanA P a) (fanA P (a + 1 + d + 1))
        = cross2 (fanA P 1) (fanA P a) * cross2 (fanA P (a + 1 + d)) (fanA P (a + 1 + d + 1))
          + cross2 (fanA P 1) (fanA P (a + 1 + d + 1)) * cross2 (fanA P a) (fanA P (a + 1 + d)) := by
      simp only [cross2]; ring
    have hpos : 0 < cross2 (fanA P 1) (fanA P (a + 1 + d)) * cross2 (fanA P a) (fanA P (a + 1 + d + 1)) := by
      rw [key]; exact add_pos (mul_pos hX h1) (mul_pos hZ ih')
    by_contra hneg
    nlinarith [hY, not_lt.1 hneg]

theorem fan_cross_lt {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hb : b < M) :
    0 < cross2 (fanA P a) (fanA P b) := by
  rcases Nat.eq_or_lt_of_le ha with rfl | ha2
  · exact fan_cross_one P (by omega) hb
  · obtain ⟨d, rfl⟩ : ∃ d, b = a + 1 + d := ⟨b - (a + 1), by omega⟩
    exact fan_cross_lt_aux P a ha2 d hb

theorem fan_edge0 {x : Plane} (hx : x ∈ P.carrier) : 0 ≤ cross2 (fanA P 1) (x - fanV P 0) := by
  have h := hx 0
  have e1 : fanA P 1 = P.v (0 + 1) - P.v 0 := by simp [fanA, fanV]
  have e2 : fanV P 0 = P.v 0 := by simp [fanV]
  rw [e1, e2]; exact h

theorem fan_edgeLast (hM : 3 ≤ M) {x : Plane} (hx : x ∈ P.carrier) :
    cross2 (fanA P (M - 1)) (x - fanV P 0) ≤ 0 := by
  have h := hx ((M - 1 : ℕ) : Fin M)
  have e : ((M - 1 : ℕ) : Fin M) + 1 = 0 := by
    have h3 : M - 1 + 1 = M := by omega
    have h4 : (((M - 1 + 1 : ℕ)) : Fin M) = 0 := by rw [h3]; exact Fin.natCast_self M
    rwa [Nat.cast_add, Nat.cast_one] at h4
  rw [e] at h
  have e2 : fanV P 0 = P.v 0 := by simp [fanV]
  have e3 : cross2 (P.v 0 - P.v ((M - 1 : ℕ) : Fin M)) (x - P.v ((M - 1 : ℕ) : Fin M))
      = - cross2 (fanA P (M - 1)) (x - fanV P 0) := by
    simp only [fanA, fanV, Nat.cast_zero, cross2, PiLp.sub_apply]; ring
  rw [e3] at h; linarith

theorem fan_edge_k {k : ℕ} {x : Plane} (hx : x ∈ P.carrier) :
    0 ≤ cross2 (fanA P (k + 1) - fanA P k) (x - fanV P 0 - fanA P k) := by
  have h := hx (k : Fin M)
  have e1 : fanA P (k + 1) - fanA P k = P.v ((k : Fin M) + 1) - P.v (k : Fin M) := by
    simp only [fanA, fanV, Nat.cast_succ]; abel
  have e2 : x - fanV P 0 - fanA P k = x - P.v (k : Fin M) := by
    simp only [fanA, fanV]; abel
  rw [e1, e2]; exact h

theorem triSet_subset_carrier {k : ℕ} (hk : k + 1 < M) :
    triSet (fanV P 0) (fanA P k) (fanA P (k + 1)) ⊆ P.carrier := by
  intro x hx
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := (mem_triSet _ _ _ _).1 hx
  intro i
  have h0 := vert_nonneg P i 0
  have h1 := vert_nonneg P i (k : Fin M)
  have h2 := vert_nonneg P i ((k + 1 : ℕ) : Fin M)
  have e : cross2 (P.v (i + 1) - P.v i) (fanV P 0 + s • fanA P k + t • fanA P (k + 1) - P.v i)
      = (1 - s - t) * cross2 (P.v (i + 1) - P.v i) (P.v 0 - P.v i)
        + s * cross2 (P.v (i + 1) - P.v i) (P.v (k : Fin M) - P.v i)
        + t * cross2 (P.v (i + 1) - P.v i) (P.v ((k + 1 : ℕ) : Fin M) - P.v i) := by
    simp only [cross2, fanA, fanV, Nat.cast_zero, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    ring
  rw [e]
  have h3 : 0 ≤ 1 - s - t := by linarith
  exact add_nonneg (add_nonneg (mul_nonneg h3 h0) (mul_nonneg hs h1)) (mul_nonneg ht h2)

theorem fan_cover (hM : 3 ≤ M) {x : Plane} (hx : x ∈ P.carrier) :
    ∃ i ∈ Finset.range (M - 2), x ∈ fanT P i := by
  have h1 : 0 ≤ cross2 (fanA P 1) (x - fanV P 0) := fan_edge0 P hx
  have hl := fan_edgeLast P hM hx
  set p : ℕ → Prop := fun i => 0 ≤ cross2 (fanA P (i + 1)) (x - fanV P 0) with hp
  have hp0 : p 0 := by simpa [hp] using h1
  have hile : Nat.findGreatest p (M - 3) ≤ M - 3 := Nat.findGreatest_le _
  have hpi : p (Nat.findGreatest p (M - 3)) := Nat.findGreatest_spec (P := p) (Nat.zero_le _) hp0
  generalize hi : Nat.findGreatest p (M - 3) = i at hile hpi
  have hnext : cross2 (fanA P (i + 1 + 1)) (x - fanV P 0) ≤ 0 := by
    rcases Nat.lt_or_ge i (M - 3) with hlt | hge
    · have := Nat.findGreatest_is_greatest (P := p) (n := M - 3) (k := i + 1)
        (by rw [hi]; exact Nat.lt_succ_self i) (by omega)
      exact not_le.1 this |>.le
    · have e : i + 1 + 1 = M - 1 := by omega
      rw [e]; exact hl
  have hD := fan_cross_succ P (k := i + 1) (by omega) (by omega)
  have hfi : 0 ≤ cross2 (fanA P (i + 1)) (x - fanV P 0) := hpi
  have hedge := fan_edge_k P (k := i + 1) hx
  have hdec := decomp2 (fanA P (i + 1)) (fanA P (i + 1 + 1)) (x - fanV P 0) hD.ne'
  refine ⟨i, Finset.mem_range.2 (by omega), ?_⟩
  unfold fanT
  rw [mem_triSet]
  refine ⟨-(cross2 (fanA P (i + 1 + 1)) (x - fanV P 0)) / cross2 (fanA P (i + 1)) (fanA P (i + 1 + 1)),
    cross2 (fanA P (i + 1)) (x - fanV P 0) / cross2 (fanA P (i + 1)) (fanA P (i + 1 + 1)),
    div_nonneg (by linarith) hD.le, div_nonneg hfi hD.le, ?_, ?_⟩
  · rw [← add_div, div_le_one hD]
    have : cross2 (fanA P (i + 1 + 1) - fanA P (i + 1)) (x - fanV P 0 - fanA P (i + 1))
        = cross2 (fanA P (i + 1 + 1)) (x - fanV P 0) + cross2 (fanA P (i + 1)) (fanA P (i + 1 + 1))
          - cross2 (fanA P (i + 1)) (x - fanV P 0) := by
      simp only [cross2, PiLp.sub_apply]; ring
    linarith
  · rw [add_assoc, ← hdec]; abel

theorem fan_disjoint {i j : ℕ} (hij : i < j) (hj : j < M - 2) : volume (fanT P i ∩ fanT P j) = 0 := by
  have hDk := fan_cross_succ P (k := i + 1) (by omega) (by omega)
  have hDl := fan_cross_succ P (k := j + 1) (by omega) (by omega)
  have hne : fanA P (i + 1 + 1) ≠ 0 := by
    intro h; rw [h] at hDk; simp [cross2] at hDk
  refine measure_mono_null ?_ (volume_cross2_zero (fanA P (i + 1 + 1)) (fanV P 0) hne)
  rintro x ⟨hx1, hx2⟩
  obtain ⟨s, t, hs, ht, -, hxe⟩ := (mem_triSet _ _ _ _).1 hx1
  obtain ⟨s', t', hs', ht', -, hxe'⟩ := (mem_triSet _ _ _ _).1 hx2
  have c1 : cross2 (fanA P (j + 1)) (x - fanV P 0)
      = s * cross2 (fanA P (j + 1)) (fanA P (i + 1)) + t * cross2 (fanA P (j + 1)) (fanA P (i + 1 + 1)) := by
    rw [hxe]; simp only [cross2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have c2 : cross2 (fanA P (j + 1)) (x - fanV P 0)
      = t' * cross2 (fanA P (j + 1)) (fanA P (j + 1 + 1)) := by
    rw [hxe']; simp only [cross2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have anti : ∀ u v : Plane, cross2 u v = - cross2 v u := by
    intro u v; simp only [cross2]; ring
  have ca : cross2 (fanA P (j + 1)) (fanA P (i + 1)) < 0 := by
    have := fan_cross_lt P (a := i + 1) (b := j + 1) (by omega) (by omega) (by omega)
    rw [anti]; linarith
  have cb : cross2 (fanA P (j + 1)) (fanA P (i + 1 + 1)) ≤ 0 := by
    by_cases hj1 : j = i + 1
    · subst hj1; exact le_of_eq (by simp only [cross2]; ring)
    · have := fan_cross_lt P (a := i + 1 + 1) (b := j + 1) (by omega) (by omega) (by omega)
      rw [anti]; linarith
  have hnn : 0 ≤ t' * cross2 (fanA P (j + 1)) (fanA P (j + 1 + 1)) := mul_nonneg ht' hDl.le
  have hsz : s = 0 := by
    by_contra hsne
    have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hsne)
    nlinarith [mul_neg_of_pos_of_neg hspos ca, mul_nonpos_of_nonneg_of_nonpos ht cb]
  show cross2 (fanA P (i + 1 + 1)) (x - fanV P 0) = 0
  rw [hxe, hsz]
  simp only [cross2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem carrier_eq_iUnion (hM : 3 ≤ M) : P.carrier = ⋃ i ∈ Finset.range (M - 2), fanT P i := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := fan_cover P hM hx
    exact Set.mem_iUnion₂.2 ⟨i, hi, hxi⟩
  · refine Set.iUnion₂_subset fun i hi => ?_
    have := Finset.mem_range.1 hi
    exact triSet_subset_carrier P (k := i + 1) (by omega)

theorem volume_carrier_fan (hM : 3 ≤ M) :
    volume P.carrier = ENNReal.ofReal
      ((∑ i ∈ Finset.range (M - 2), cross2 (fanA P (i + 1)) (fanA P (i + 1 + 1))) / 2) := by
  rw [carrier_eq_iUnion P hM, measure_biUnion_finset₀]
  · rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.1 hi
      have hD := fan_cross_succ P (k := i + 1) (by omega) (by omega)
      unfold fanT
      rw [volume_triSet, abs_of_pos hD]
    · intro i hi
      have := Finset.mem_range.1 hi
      have hD := fan_cross_succ P (k := i + 1) (by omega) (by omega)
      exact div_nonneg hD.le (by norm_num)
  · intro i hi j hj hne
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    show volume (fanT P i ∩ fanT P j) = 0
    rcases lt_or_gt_of_ne hne with h | h
    · exact fan_disjoint P h hj
    · rw [Set.inter_comm]; exact fan_disjoint P h hi
  · intro i _
    exact (isCompact_triSet _ _ _).measurableSet.nullMeasurableSet

theorem fanE_eq (j : Fin M) : P.e j = fanE P (j : ℕ) := by
  unfold ConvPoly.e fanE fanV
  rw [Nat.cast_succ, Fin.cast_val_eq_self]

theorem sum_fanE (w : Plane) :
    ∀ k : ℕ, ∑ j ∈ Finset.range k, cross2 (fanE P j) w = cross2 (fanA P k) w := by
  intro k
  induction k with
  | zero => simp [fanA, cross2]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [cross2, fanE, fanA, PiLp.sub_apply]; ring

theorem shoelace_eq_fan (hM : 3 ≤ M) :
    (∑ j : Fin M, ∑ k : Fin M, if j < k then cross2 (P.e j) (P.e k) else 0)
      = ∑ i ∈ Finset.range (M - 2), cross2 (fanA P (i + 1)) (fanA P (i + 1 + 1)) := by
  have h1 : ∀ j : Fin M, (∑ k : Fin M, if j < k then cross2 (P.e j) (P.e k) else 0)
      = ∑ k ∈ Finset.range M, if (j : ℕ) < k then cross2 (fanE P j) (fanE P k) else 0 := by
    intro j
    rw [← Fin.sum_univ_eq_sum_range (fun k => if (j : ℕ) < k then cross2 (fanE P j) (fanE P k) else 0) M]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [fanE_eq, fanE_eq]; simp only [Fin.lt_def]
  refine (Finset.sum_congr rfl fun j _ => h1 j).trans
    ((Fin.sum_univ_eq_sum_range
      (fun j : ℕ => ∑ k ∈ Finset.range M, if j < k then cross2 (fanE P j) (fanE P k) else 0) M).trans ?_)
  rw [Finset.sum_comm]
  have h2 : ∀ k ∈ Finset.range M,
      (∑ j ∈ Finset.range M, if j < k then cross2 (fanE P j) (fanE P k) else 0)
        = cross2 (fanA P k) (fanE P k) := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    rw [← Finset.sum_filter, ← sum_fanE P (fanE P k) k]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [Finset.sum_congr rfl h2]
  obtain ⟨n, hn⟩ : ∃ n, M = n + 2 := ⟨M - 2, by omega⟩
  have hn' : M - 2 = n := by omega
  have hr : Finset.range M = Finset.range (n + 2) := by rw [hn]
  have hVM : fanV P (n + 2) = fanV P 0 := by rw [← hn]; simp [fanV]
  rw [hn', hr, Finset.sum_range_succ', Finset.sum_range_succ]
  have g0 : cross2 (fanA P 0) (fanE P 0) = 0 := by simp [fanA, cross2]
  have gn : cross2 (fanA P (n + 1)) (fanE P (n + 1)) = 0 := by
    have : fanE P (n + 1) = - fanA P (n + 1) := by
      simp only [fanE, fanA, hVM]; abel
    rw [this]; simp only [cross2, PiLp.neg_apply]; ring
  rw [g0, gn, add_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : fanE P (i + 1) = fanA P (i + 1 + 1) - fanA P (i + 1) := by
    simp only [fanE, fanA]; abel
  rw [this]; simp only [cross2, PiLp.sub_apply]; ring

theorem volume_carrier_shoelace (hM : 3 ≤ M) :
    volume P.carrier = ENNReal.ofReal
      ((∑ j : Fin M, ∑ k : Fin M, if j < k then cross2 (P.e j) (P.e k) else 0) / 2) := by
  rw [shoelace_eq_fan P hM]; exact volume_carrier_fan P hM

end Fan

#print axioms Erdos634.Draft.LaczFormal.Thm21.volume_carrier_shoelace

end Erdos634.Draft.LaczFormal.Thm21
