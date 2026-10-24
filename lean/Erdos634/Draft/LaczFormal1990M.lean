import Mathlib
import Erdos634.Draft.LaczFormal1990I
import Erdos634.CongruentAngles
import Erdos634.RegionDissection
import Erdos634.CertCoord

/-!
# Laczkovich, DCG 48 (2012), Lemma 3.9 (B4 walk), part M: local interior-overlap geometry on a rectangle side

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (DCG 48 (2012), Lemma 3.9), Beeson-Zhang.
`interior_above_base`, `interior_above_vertex` (explicit barycentric points above a base), `base_overlap` (two tiles with
edges on `y=0`, apexes on one side, disjoint interiors: open base intervals disjoint), `junction_overlap` (obtuse-obtuse
junction overlaps), `obtuse_cross` (obtuse angle at a base vertex puts the apex beyond the vertex).
-/

open Erdos634.Geometry Erdos634.CertCoord

namespace Erdos634.Laczkovich.L1990M

theorem mem_interior_of_weights (T : Tri) (w : Fin 3 → ℝ) (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) :
    (∑ i, w i • T.pts i) ∈ interior T.carrier := by
  have hc : ∀ i, T.basis.coord i (∑ j, w j • T.pts j) = w i := by
    intro i
    have h1 := T.basis.coord_apply_combination_of_mem (Finset.mem_univ i) (w := w) (by simpa using hs)
    rw [Finset.univ.affineCombination_eq_linear_combination _ _ (by simpa using hs)] at h1
    simpa using h1
  obtain ⟨r, hr, hsub⟩ := T.ball_subset_of_pos (x := ∑ j, w j • T.pts j) (fun i => by rw [hc i]; exact hw i)
  exact mem_interior.mpr ⟨Metric.ball _ r, hsub, Metric.isOpen_ball, Metric.mem_ball_self hr⟩

theorem interior_of_three (T : Tri) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hs : a + b + c = 1) :
    a • T.pts i + b • T.pts j + c • T.pts k ∈ interior T.carrier := by
  have key : ∀ (f : Fin 3 → Plane), (∑ l : Fin 3, (if l = i then a else if l = j then b else c) • f l)
      = a • f i + b • f j + c • f k := by
    intro f
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [Fin.sum_univ_three] <;> abel
  have hsum : ∑ l : Fin 3, (if l = i then a else if l = j then b else c) = 1 := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [Fin.sum_univ_three] <;> linarith
  rw [← key]
  refine mem_interior_of_weights T _ (fun l => ?_) hsum
  by_cases h1 : l = i
  · rw [if_pos h1]; exact ha
  · by_cases h2 : l = j
    · rw [if_neg h1, if_pos h2]; exact hb
    · rw [if_neg h1, if_neg h2]; exact hc


theorem plane_eq_mkPt {z : Plane} {p t : ℝ} (h0 : z 0 = p) (h1 : z 1 = t) : z = mkPt p t := by
  ext l; fin_cases l <;> simp [h0, h1]

theorem comb3_apply (P Q R : Plane) (a b c : ℝ) (l : Fin 2) :
    (a • P + b • Q + c • R) l = a * P l + b * Q l + c * R l := by
  simp [PiLp.add_apply, PiLp.smul_apply]

theorem interior_above_vertex (T : Tri) {m n k : Fin 3} (hmn : m ≠ n) (hmk : m ≠ k) (hnk : n ≠ k)
    (hm : T.pts m 1 = 0) (hn : T.pts n 1 = 0)
    (hcond : 0 < (T.pts m 0 - T.pts k 0) * (T.pts n 0 - T.pts m 0)) :
    ∃ δ > 0, ∀ t : ℝ, 0 < t / T.pts k 1 → |t| < δ → mkPt (T.pts m 0) t ∈ interior T.carrier := by
  set u := T.pts m 0 with hu
  set b := T.pts n 0 with hb
  set a := T.pts k 0 with ha
  set H := T.pts k 1 with hH
  by_cases hH0 : H = 0
  · exact ⟨1, one_pos, fun t ht _ => by simp [hH0] at ht⟩
  have hbu : b - u ≠ 0 := by
    intro h; rw [h] at hcond; simp at hcond
  set q := (u - a) / (b - u) with hq
  have hqb : q * (b - u) = u - a := by rw [hq]; field_simp
  have hqpos : 0 < q := by
    have : q = (u - a) * (b - u) / (b - u) ^ 2 := by rw [hq]; field_simp
    rw [this]; positivity
  have hHpos : 0 < |H| := abs_pos.mpr hH0
  refine ⟨|H| / (1 + q), by positivity, fun t ht htd => ?_⟩
  set ε := t / H with hε
  have hεt : t = ε * H := by rw [hε]; field_simp
  have habs : |t| = ε * |H| := by rw [hεt, abs_mul, abs_of_pos ht]
  have hεlt : ε * (1 + q) < 1 := by
    rw [habs] at htd
    rw [lt_div_iff₀ (by positivity)] at htd
    nlinarith
  have hw := interior_of_three T hmn hmk hnk (a := 1 - ε - ε * q) (b := ε * q) (c := ε)
    (by nlinarith) (by positivity) ht (by ring)
  convert hw using 1
  symm
  apply plane_eq_mkPt
  · rw [comb3_apply, ← hu, ← hb, ← ha]
    nlinarith [hqb]
  · rw [comb3_apply, hm, hn, ← hH, hεt]; ring


theorem interior_above_base (T : Tri) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : T.pts i 1 = 0) (hj : T.pts j 1 = 0) (hlt : T.pts i 0 < T.pts j 0) {p : ℝ}
    (hp1 : T.pts i 0 < p) (hp2 : p < T.pts j 0) :
    ∃ δ > 0, ∀ t : ℝ, 0 < t / T.pts k 1 → |t| < δ → mkPt p t ∈ interior T.carrier := by
  set xi := T.pts i 0 with hxi
  set xj := T.pts j 0 with hxj
  set a := T.pts k 0 with ha
  set H := T.pts k 1 with hH
  by_cases hH0 : H = 0
  · exact ⟨1, one_pos, fun t ht _ => by simp [hH0] at ht⟩
  have hHpos : 0 < |H| := abs_pos.mpr hH0
  set c1 := xj - p with hc1
  set c2 := p - xi with hc2
  have hc1p : 0 < c1 := by rw [hc1]; linarith
  have hc2p : 0 < c2 := by rw [hc2]; linarith
  set A := |a - xj| + |a - xi| + 1 with hA
  have hApos : 0 < A := by positivity
  set e0 := min c1 c2 / A with he0
  have he0p : 0 < e0 := by positivity
  have hΔ : 0 < xj - xi := by linarith
  refine ⟨|H| * e0, by positivity, fun t ht htd => ?_⟩
  set ε := t / H with hε
  have hεt : t = ε * H := by rw [hε]; field_simp
  have habs : |t| = ε * |H| := by rw [hεt, abs_mul, abs_of_pos ht]
  have hεlt : ε < e0 := by
    rw [habs] at htd
    by_contra hcon
    push Not at hcon
    have := mul_le_mul_of_nonneg_right hcon hHpos.le
    nlinarith
  have hεA : ε * A < min c1 c2 := by
    have := (lt_div_iff₀ hApos).mp hεlt
    linarith
  have hm1 : min c1 c2 ≤ c1 := min_le_left _ _
  have hm2 : min c1 c2 ≤ c2 := min_le_right _ _
  have h1 : ε * |a - xj| ≤ ε * A := by
    apply mul_le_mul_of_nonneg_left _ ht.le; rw [hA]; linarith [abs_nonneg (a - xi)]
  have h2 : ε * |a - xi| ≤ ε * A := by
    apply mul_le_mul_of_nonneg_left _ ht.le; rw [hA]; linarith [abs_nonneg (a - xj)]
  have h3 : -(ε * |a - xj|) ≤ ε * (a - xj) := by
    have := mul_le_mul_of_nonneg_left (neg_abs_le (a - xj)) ht.le
    linarith
  have h4 : ε * (a - xi) ≤ ε * |a - xi| := mul_le_mul_of_nonneg_left (le_abs_self _) ht.le
  have hNi : 0 < c1 + ε * (a - xj) := by linarith
  have hNj : 0 < c2 - ε * (a - xi) := by linarith
  have hw := interior_of_three T hij hik hjk (a := (c1 + ε * (a - xj)) / (xj - xi))
    (b := (c2 - ε * (a - xi)) / (xj - xi)) (c := ε) (by positivity) (by positivity) ht
    (by rw [hc1, hc2]; field_simp; ring)
  convert hw using 1
  symm
  apply plane_eq_mkPt
  · rw [comb3_apply, ← hxi, ← hxj, ← ha, hc1, hc2]
    field_simp
    ring
  · rw [comb3_apply, hi, hj, ← hH, hεt]; ring


/-- choose a common height `t` for two apex heights of the same sign. -/
theorem common_t {H₁ H₂ δ : ℝ} (h : 0 < H₁ * H₂) (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t / H₁ ∧ 0 < t / H₂ ∧ |t| < δ := by
  rcases lt_or_gt_of_ne (show H₁ ≠ 0 by rintro rfl; simp at h) with h1 | h1
  · have h2 : H₂ < 0 := by nlinarith
    exact ⟨-(δ/2), div_pos_of_neg_of_neg (by linarith) h1, div_pos_of_neg_of_neg (by linarith) h2,
      by rw [abs_neg, abs_of_pos (by linarith)]; linarith⟩
  · have h2 : 0 < H₂ := by nlinarith
    exact ⟨δ/2, div_pos (by linarith) h1, div_pos (by linarith) h2,
      by rw [abs_of_pos (by linarith)]; linarith⟩

/-- **Overlap lemma (W).**  Two tiles with disjoint interiors, each having an edge on `y = 0`, with apexes on the
same side: the open base intervals are disjoint. -/
theorem base_overlap {S T : Tri} (hd : Disjoint (interior S.carrier) (interior T.carrier))
    {i j k i' j' k' : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hij' : i' ≠ j') (hik' : i' ≠ k') (hjk' : j' ≠ k')
    (hi : S.pts i 1 = 0) (hj : S.pts j 1 = 0) (hlt : S.pts i 0 < S.pts j 0)
    (hi' : T.pts i' 1 = 0) (hj' : T.pts j' 1 = 0) (hlt' : T.pts i' 0 < T.pts j' 0)
    (hsame : 0 < S.pts k 1 * T.pts k' 1) :
    ¬ (max (S.pts i 0) (T.pts i' 0) < min (S.pts j 0) (T.pts j' 0)) := by
  intro hov
  set p := (max (S.pts i 0) (T.pts i' 0) + min (S.pts j 0) (T.pts j' 0)) / 2 with hp
  have h1 : S.pts i 0 < p := by
    have := le_max_left (S.pts i 0) (T.pts i' 0); rw [hp]; linarith
  have h2 : T.pts i' 0 < p := by
    have := le_max_right (S.pts i 0) (T.pts i' 0); rw [hp]; linarith
  have h3 : p < S.pts j 0 := by
    have := min_le_left (S.pts j 0) (T.pts j' 0); rw [hp]; linarith
  have h4 : p < T.pts j' 0 := by
    have := min_le_right (S.pts j 0) (T.pts j' 0); rw [hp]; linarith
  obtain ⟨δ₁, hδ₁, hS⟩ := interior_above_base S hij hik hjk hi hj hlt h1 h3
  obtain ⟨δ₂, hδ₂, hT⟩ := interior_above_base T hij' hik' hjk' hi' hj' hlt' h2 h4
  obtain ⟨t, ht1, ht2, htd⟩ := common_t hsame (lt_min hδ₁ hδ₂)
  exact Set.disjoint_left.mp hd (hS t ht1 (lt_of_lt_of_le htd (min_le_left _ _)))
    (hT t ht2 (lt_of_lt_of_le htd (min_le_right _ _)))

/-- **Junction lemma.**  Tiles `S` (base ending at `u`, apex to the right of `u`) and `T` (base starting at `u`,
apex to the left of `u`), apexes on the same side: interiors meet. -/
theorem junction_overlap {S T : Tri} (hd : Disjoint (interior S.carrier) (interior T.carrier))
    {m n k m' n' k' : Fin 3} (hmn : m ≠ n) (hmk : m ≠ k) (hnk : n ≠ k)
    (hmn' : m' ≠ n') (hmk' : m' ≠ k') (hnk' : n' ≠ k')
    (hm : S.pts m 1 = 0) (hn : S.pts n 1 = 0) (hm' : T.pts m' 1 = 0) (hn' : T.pts n' 1 = 0)
    (hu : T.pts m' 0 = S.pts m 0)
    (hnS : S.pts n 0 < S.pts m 0) (hkS : S.pts m 0 < S.pts k 0)
    (hnT : T.pts m' 0 < T.pts n' 0) (hkT : T.pts k' 0 < T.pts m' 0)
    (hsame : 0 < S.pts k 1 * T.pts k' 1) : False := by
  obtain ⟨δ₁, hδ₁, hS⟩ := interior_above_vertex S hmn hmk hnk hm hn (by nlinarith)
  obtain ⟨δ₂, hδ₂, hT⟩ := interior_above_vertex T hmn' hmk' hnk' hm' hn' (by nlinarith)
  obtain ⟨t, ht1, ht2, htd⟩ := common_t hsame (lt_min hδ₁ hδ₂)
  have := hS t ht1 (lt_of_lt_of_le htd (min_le_left _ _))
  have h2 := hT t ht2 (lt_of_lt_of_le htd (min_le_right _ _))
  rw [hu] at h2
  exact Set.disjoint_left.mp hd this h2

/-- obtuse angle at a base vertex puts the apex on the far side of the vertex from the other base vertex. -/
theorem obtuse_cross {T : Tri} {m n k : Fin 3} (hmn : m ≠ n) (hmk : m ≠ k) (hnk : n ≠ k)
    (hn : T.pts n 1 = T.pts m 1)
    (hang : Real.pi / 2 < cornerAngle (T.pts n) (T.pts m) (T.pts k)) :
    (T.pts n 0 - T.pts m 0) * (T.pts k 0 - T.pts m 0) < 0 := by
  have hcos : Real.cos (cornerAngle (T.pts n) (T.pts m) (T.pts k)) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hang (by
      have := EuclideanGeometry.angle_le_pi (V := Plane) (T.pts n) (T.pts m) (T.pts k)
      unfold cornerAngle; linarith [Real.pi_pos])
  unfold cornerAngle at hcos
  rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle] at hcos
  simp only [vsub_eq_sub] at hcos
  have hne1 : T.pts n - T.pts m ≠ 0 := sub_ne_zero.mpr (fun h => hmn.symm (T.indep.injective h))
  have hne2 : T.pts k - T.pts m ≠ 0 := sub_ne_zero.mpr (fun h => hmk.symm (T.indep.injective h))
  have hpos : 0 < ‖T.pts n - T.pts m‖ * ‖T.pts k - T.pts m‖ :=
    mul_pos (norm_pos_iff.mpr hne1) (norm_pos_iff.mpr hne2)
  have hin : inner ℝ (T.pts n - T.pts m) (T.pts k - T.pts m) < 0 := by
    rw [div_neg_iff] at hcos
    rcases hcos with ⟨h, h'⟩ | ⟨h, h'⟩
    · linarith
    · exact h
  have : inner ℝ (T.pts n - T.pts m) (T.pts k - T.pts m)
      = (T.pts n 0 - T.pts m 0) * (T.pts k 0 - T.pts m 0) + 0 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct, hn]
    ring
  linarith

end Erdos634.Laczkovich.L1990M
