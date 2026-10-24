import Erdos634.Draft.BeesonFan9Geom
import Erdos634.R143TilingBridge
import Mathlib.NumberTheory.Niven

/-!
# FAN9 audit witness: the hypotheses of `lemma31_two_c_edges` (printed (i)-(v), `a < b < c`) hold on a real dissection

NOTE, UNAUDITED.  Credit: Beeson-Rosu, Zhang, Laczkovich, Paliy.  The kernel-checked 143-tiling of the triangle `(39, 49, 55)` by the
`(3, 5, 7)` tile (model squared sides `1764, 4900, 9604`), model vertices relabelled by `k + 2` so that `a = d12 = 42 < b = d02 = 70 < c = d01 = 98`.
Its tile has `gamma = 2 pi / 3 > pi/2`, `alpha = arccos (13/14)` (Niven: `alpha/pi` irrational, so `alpha/beta` irrational since `alpha + beta = pi/3`),
every corner of the target is acute (so no tile has `gamma` at a corner), no tile edge is a whole side, `a, b` are not integer multiples of each other.
So `lemma31_two_c_edges` is NOT vacuous: it applies to this real tiling and (as it must) the side carries at least two `c` edges.
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.Geometry.Dissection Erdos634.SideWall Erdos634.Draft.BeesonFan

namespace Erdos634.Draft.BeesonFan9

theorem sq_to_val {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (h : x ^ 2 = c ^ 2) : x = c := by
  nlinarith [sq_nonneg (x - c), sq_nonneg (x + c)]

theorem cos_corner (p q r : Plane) (hpq : p ≠ q) (hrq : r ≠ q) :
    Real.cos (cornerAngle p q r) * (2 * dist p q * dist r q) = dist p q ^ 2 + dist r q ^ 2 - dist p r ^ 2 := by
  have := EuclideanGeometry.law_cos (V := Plane) p q r
  unfold cornerAngle
  nlinarith [this]

theorem corner_acute_of (p q r : Plane) (hpq : p ≠ q) (hrq : r ≠ q) (h : dist p r ^ 2 < dist p q ^ 2 + dist r q ^ 2) :
    cornerAngle p q r < Real.pi / 2 := by
  have h1 := cos_corner p q r hpq hrq
  have hp : 0 < dist p q := dist_pos.mpr hpq
  have hr : 0 < dist r q := dist_pos.mpr hrq
  have hcos : 0 < Real.cos (cornerAngle p q r) := by
    by_contra hc; push_neg at hc
    have : Real.cos (cornerAngle p q r) * (2 * dist p q * dist r q) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hc (by positivity)
    linarith
  by_contra hc; push_neg at hc
  have hle : cornerAngle p q r ≤ Real.pi := EuclideanGeometry.angle_le_pi _ _ _
  have := Real.cos_nonpos_of_pi_div_two_le_of_le hc (by linarith)
  linarith

set_option maxHeartbeats 1600000 in
theorem lemma31_hyps_witness :
    ∃ D : CongruentDissection 143, Real.pi / 2 < mA D 2 ∧ (¬ ∃ q : ℚ, mA D 0 = (q : ℝ) * mA D 1) ∧
      (∀ k : Fin 3, (∀ i, (D.tile i).localAngle (D.target.pts k) ≠ mA D 2) ∧
        (∀ i, (D.tile i).localAngle (D.target.pts (k + 1)) ≠ mA D 2) ∧
        NotSingleEdge D.toDissection k ∧ Hyp4 D k) ∧
      dist (D.model.pts 1) (D.model.pts 2) < dist (D.model.pts 0) (D.model.pts 2) ∧
      dist (D.model.pts 0) (D.model.pts 2) < dist (D.model.pts 0) (D.model.pts 1) ∧
      (∀ j : Fin 3, D.target.localAngle (D.target.pts j) < mA D 2) := by
  obtain ⟨D0, t1, t2, t3, m1, m2, m3⟩ := Erdos634.R143TilingBridge.r143_dissection_shape
  set D := D0.relabelModel (Equiv.addRight (2 : Fin 3)) with hD
  have e1 : (1 + 2 : Fin 3) = 0 := by decide
  have e2 : (2 + 2 : Fin 3) = 1 := by decide
  have e3 : (0 + 2 : Fin 3) = 2 := by decide
  -- model side lengths of D0
  have v01 : dist (D0.model.pts 0) (D0.model.pts 1) = 42 := sq_to_val dist_nonneg (by norm_num) (by rw [m1]; norm_num)
  have v12 : dist (D0.model.pts 1) (D0.model.pts 2) = 70 := sq_to_val dist_nonneg (by norm_num) (by rw [m2]; norm_num)
  have v20 : dist (D0.model.pts 2) (D0.model.pts 0) = 98 := sq_to_val dist_nonneg (by norm_num) (by rw [m3]; norm_num)
  have v10 : dist (D0.model.pts 1) (D0.model.pts 0) = 42 := by rw [dist_comm]; exact v01
  have v21 : dist (D0.model.pts 2) (D0.model.pts 1) = 70 := by rw [dist_comm]; exact v12
  have v02 : dist (D0.model.pts 0) (D0.model.pts 2) = 98 := by rw [dist_comm]; exact v20
  have hDm : ∀ k, D.model.pts k = D0.model.pts (k + 2) := fun k => rfl
  have d12 : dist (D.model.pts 1) (D.model.pts 2) = 42 := by rw [hDm, hDm, e1, e2]; exact v01
  have d02 : dist (D.model.pts 0) (D.model.pts 2) = 70 := by rw [hDm, hDm, e3, e2]; exact v21
  have d01 : dist (D.model.pts 0) (D.model.pts 1) = 98 := by rw [hDm, hDm, e3, e1]; exact v20
  have hne : ∀ x y : Fin 3, x ≠ y → D0.model.pts x ≠ D0.model.pts y := fun x y h hh =>
    h (D0.model.indep.injective hh)
  have hgam : mA D 2 = cornerAngle (D0.model.pts 2) (D0.model.pts 1) (D0.model.pts 0) := by
    show cornerAngle (D0.model.pts (2 + 1 + 2)) (D0.model.pts (2 + 2)) (D0.model.pts (2 + 2 + 2)) = _
    have a1 : (2 + 1 + 2 : Fin 3) = 2 := by decide
    have a2 : (2 + 2 + 2 : Fin 3) = 0 := by decide
    rw [a1, a2, e2]
  have halp : mA D 0 = cornerAngle (D0.model.pts 0) (D0.model.pts 2) (D0.model.pts 1) := by
    show cornerAngle (D0.model.pts (0 + 1 + 2)) (D0.model.pts (0 + 2)) (D0.model.pts (0 + 2 + 2)) = _
    have a1 : (0 + 1 + 2 : Fin 3) = 0 := by decide
    have a2 : (0 + 2 + 2 : Fin 3) = 1 := by decide
    rw [a1, a2, e3]
  have cg := cos_corner (D0.model.pts 2) (D0.model.pts 1) (D0.model.pts 0) (hne 2 1 (by decide)) (hne 0 1 (by decide))
  rw [v21, v01, v20] at cg
  have cgval : Real.cos (mA D 2) = -1 / 2 := by
    rw [hgam]; nlinarith [cg]
  have ca := cos_corner (D0.model.pts 0) (D0.model.pts 2) (D0.model.pts 1) (hne 0 2 (by decide)) (hne 1 2 (by decide))
  rw [v02, v12, v01] at ca
  have caval : Real.cos (mA D 0) = 13 / 14 := by
    rw [halp]; nlinarith [ca]
  have hsum := mA_sum D
  have hn0 : 0 ≤ mA D 0 := EuclideanGeometry.angle_nonneg _ _ _
  have hn1 : 0 ≤ mA D 1 := EuclideanGeometry.angle_nonneg _ _ _
  have hg0 : 0 ≤ mA D 2 := EuclideanGeometry.angle_nonneg _ _ _
  have hgle : mA D 2 ≤ Real.pi := by linarith
  have hγ : Real.pi / 2 < mA D 2 := by
    by_contra hc; push_neg at hc
    have := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) hc
    linarith
  have hH1 : ¬ ∃ r : ℚ, mA D 0 = (r : ℝ) * Real.pi := by
    rintro ⟨r, hr⟩
    have := niven (θ := mA D 0) ⟨r, hr⟩ ⟨13 / 14, by rw [caval]; norm_num⟩
    rw [caval] at this
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    norm_num at this
  have hg23 : mA D 2 = 2 * Real.pi / 3 := by
    apply Real.injOn_cos ⟨hg0, hgle⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩
    rw [cgval]
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  have hirr : ¬ ∃ q : ℚ, mA D 0 = (q : ℝ) * mA D 1 := by
    rintro ⟨q, hq⟩
    have hb : mA D 1 = Real.pi / 3 - mA D 0 := by linarith
    rw [hb] at hq
    by_cases hq1 : (q : ℝ) + 1 = 0
    · have : (q : ℝ) = -1 := by linarith
      rw [this] at hq
      linarith [Real.pi_pos]
    · apply hH1
      refine ⟨q / (3 * (q + 1)), ?_⟩
      push_cast
      field_simp
      nlinarith [hq]
  -- target
  have s01 : dist (D.target.pts 0) (D.target.pts 1) ^ 2 = 298116 := t1
  have s12 : dist (D.target.pts 1) (D.target.pts 2) ^ 2 = 470596 := t2
  have s20 : dist (D.target.pts 2) (D.target.pts 0) ^ 2 = 592900 := t3
  have s10 : dist (D.target.pts 1) (D.target.pts 0) ^ 2 = 298116 := by rw [dist_comm]; exact t1
  have s21 : dist (D.target.pts 2) (D.target.pts 1) ^ 2 = 470596 := by rw [dist_comm]; exact t2
  have s02 : dist (D.target.pts 0) (D.target.pts 2) ^ 2 = 592900 := by rw [dist_comm]; exact t3
  have tne : ∀ x y : Fin 3, x ≠ y → D.target.pts x ≠ D.target.pts y := fun x y h hh =>
    h (D.target.indep.injective hh)
  have hacute : ∀ j : Fin 3, cornerAngle (D.target.pts (j + 1)) (D.target.pts j) (D.target.pts (j + 2)) < Real.pi / 2 := by
    intro j
    fin_cases j
    · show cornerAngle (D.target.pts 1) (D.target.pts 0) (D.target.pts 2) < _
      exact corner_acute_of _ _ _ (tne _ _ (by decide)) (tne _ _ (by decide)) (by rw [s12, s10, s20]; norm_num)
    · show cornerAngle (D.target.pts 2) (D.target.pts 1) (D.target.pts 0) < _
      exact corner_acute_of _ _ _ (tne _ _ (by decide)) (tne _ _ (by decide)) (by rw [s20, s21, s01]; norm_num)
    · show cornerAngle (D.target.pts 0) (D.target.pts 2) (D.target.pts 1) < _
      exact corner_acute_of _ _ _ (tne _ _ (by decide)) (tne _ _ (by decide)) (by rw [s01, s02, s12]; norm_num)
  have hlt : ∀ j : Fin 3, cornerAngle (D.target.pts (j + 1)) (D.target.pts j) (D.target.pts (j + 2)) < mA D 2 :=
    fun j => (hacute j).trans hγ
  have tbig : ∀ k : Fin 3, 98 < dist (D.target.pts k) (D.target.pts (k + 1)) := by
    intro k
    by_contra hc; push_neg at hc
    have h0 := dist_nonneg (x := D.target.pts k) (y := D.target.pts (k + 1))
    have hsq : dist (D.target.pts k) (D.target.pts (k + 1)) ^ 2 ≤ 98 ^ 2 := by nlinarith
    fin_cases k
    · have hh : dist (D.target.pts 0) (D.target.pts 1) ^ 2 ≤ 98 ^ 2 := hsq
      rw [s01] at hh; norm_num at hh
    · have hh : dist (D.target.pts 1) (D.target.pts 2) ^ 2 ≤ 98 ^ 2 := hsq
      rw [s12] at hh; norm_num at hh
    · have hh : dist (D.target.pts 2) (D.target.pts 0) ^ 2 ≤ 98 ^ 2 := hsq
      rw [s20] at hh; norm_num at hh
  refine ⟨D, hγ, hirr, fun k => ⟨fun i h => ?_, fun i h => ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact absurd ((localAngle_le_corner D.toDissection i k).trans_lt (hlt k)) (by rw [h]; exact lt_irrefl _)
  · exact absurd ((localAngle_le_corner D.toDissection i (k + 1)).trans_lt (hlt (k + 1))) (by rw [h]; exact lt_irrefl _)
  · intro i j hij
    have hd : dist ((D.tile i).pts j) ((D.tile i).pts (j + 1)) = dist (D.target.pts k) (D.target.pts (k + 1)) := by
      rcases hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, dist_comm]
    have hel : elen D (i, j) = dist (D.target.pts k) (D.target.pts (k + 1)) := hd
    have := tbig k
    rcases elen_cases D (i, j) with h | h | h <;> rw [h] at hel <;> linarith [d12, d02, d01]
  · left
    refine ⟨?_, ?_⟩
    · rintro ⟨n, hn⟩
      rw [d02, d12] at hn
      have h : ((n * 3 : ℕ) : ℝ) = 5 := by push_cast; linarith
      have h' : n * 3 = 5 := by exact_mod_cast h
      omega
    · rintro ⟨n, hn⟩
      rw [d02, d12] at hn
      have h : ((n * 5 : ℕ) : ℝ) = 3 := by push_cast; linarith
      have h' : n * 5 = 3 := by exact_mod_cast h
      omega
  · rw [d12, d02]; norm_num
  · rw [d02, d01]; norm_num
  · intro j
    rw [Tri.localAngle_vertex]
    exact hlt j

#print axioms lemma31_hyps_witness

/-- the conclusion of `lemma31_two_c_edges` on that real tiling (sanity: the theorem applies). -/
theorem lemma31_applies_on_143 :
    ∃ D : CongruentDissection 143, ∃ k : Fin 3, ∃ (i i' : Fin 143) (a a' : Fin 3), (i, a) ≠ (i', a') ∧
      wallFun D.target k ((D.tile i).pts a) = 0 ∧ wallFun D.target k ((D.tile i).pts (a + 1)) = 0 ∧
      dist ((D.tile i).pts a) ((D.tile i).pts (a + 1)) = dist (D.model.pts 0) (D.model.pts 1) ∧
      wallFun D.target k ((D.tile i').pts a') = 0 ∧ wallFun D.target k ((D.tile i').pts (a' + 1)) = 0 ∧
      dist ((D.tile i').pts a') ((D.tile i').pts (a' + 1)) = dist (D.model.pts 0) (D.model.pts 1) := by
  obtain ⟨D, hγ, hirr, hk, hab, hbc, -⟩ := lemma31_hyps_witness
  obtain ⟨hA, hC, h5, h4⟩ := hk 0
  exact ⟨D, 0, lemma31_two_c_edges (by norm_num) D 0 hγ hirr hA hC h5 h4 hab hbc⟩

#print axioms lemma31_applies_on_143

end Erdos634.Draft.BeesonFan9
