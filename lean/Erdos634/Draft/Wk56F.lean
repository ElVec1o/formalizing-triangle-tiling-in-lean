import Erdos634.Draft.Wk56E

/-!
# Wk56F: geometry of a framed symmetric trapezoid: closed, convex, compact, and half-plane containment from the four corners

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) 411-425 (the trapezoids of Thm 2).  Tools for the cover lemma and the exact octagon.
* `trapCoords_closed`, `trapCoords_convex`, `trapCoords_box` (for `c ≥ 0`, inside `[0,B] × [0,H]`).
* `frImg_compact`, `frImg_convex`, `frImg_closed`.
* `trap_le_corners`: an affine functional `α x + β y + γ ≤ r` at the four corners holds on the whole trapezoid.
* `frImg_trap_subset`: if `⟪m, ·⟫ ≤ r` at the four corner images, the framed trapezoid lies in `{⟪m,z⟫ ≤ r}`; `frImg_trap_subset_ge` the reverse inequality.
-/

namespace Erdos634.Draft.Wk56

open Erdos634.Geometry Erdos634.Draft.Wk38
open scoped RealInnerProductSpace Pointwise

theorem trapCoords_closed (c B H : ℝ) : IsClosed (trapCoords c B H) := by
  unfold trapCoords
  simp only [Set.setOf_and]
  exact (isClosed_le continuous_const continuous_snd).inter
    ((isClosed_le continuous_snd continuous_const).inter
      ((isClosed_le (by fun_prop) continuous_fst).inter (isClosed_le continuous_fst (by fun_prop))))

theorem trapCoords_convex (c B H : ℝ) : Convex ℝ (trapCoords c B H) := by
  intro p hp q hq a b ha hb hab
  obtain ⟨p1, p2, p3, p4⟩ := hp
  obtain ⟨q1, q2, q3, q4⟩ := hq
  simp only [trapCoords, Set.mem_setOf_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  have e1 := mul_le_mul_of_nonneg_left p2 ha
  have e2 := mul_le_mul_of_nonneg_left q2 hb
  have e3 := mul_le_mul_of_nonneg_left p3 ha
  have e4 := mul_le_mul_of_nonneg_left q3 hb
  have e5 := mul_le_mul_of_nonneg_left p4 ha
  have e6 := mul_le_mul_of_nonneg_left q4 hb
  have hB1 : a * B + b * B = B := by rw [← add_mul, hab, one_mul]
  have hH1 : a * H + b * H = H := by rw [← add_mul, hab, one_mul]
  refine ⟨by nlinarith [mul_nonneg ha p1, mul_nonneg hb q1], by nlinarith, by nlinarith, by nlinarith⟩

theorem trapCoords_box {c B H : ℝ} (hc : 0 ≤ c) (hH : 0 ≤ H) : trapCoords c B H ⊆ Set.Icc 0 B ×ˢ Set.Icc 0 H := by
  rintro ⟨x, y⟩ ⟨h1, h2, h3, h4⟩
  simp only [Set.mem_prod, Set.mem_Icc]
  refine ⟨⟨by nlinarith, by nlinarith⟩, h1, h2⟩

theorem trapCoords_compact {c B H : ℝ} (hc : 0 ≤ c) (hH : 0 ≤ H) : IsCompact (trapCoords c B H) :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (trapCoords_closed c B H) (trapCoords_box hc hH)

theorem frImg_eq_image (O u v : Plane) (R : Set (ℝ × ℝ)) :
    frImg O u v R = (fun q : ℝ × ℝ => O + q.1 • u + q.2 • v) '' R := by
  ext z
  constructor
  · rintro ⟨q, hq, rfl⟩; exact ⟨q, hq, rfl⟩
  · rintro ⟨q, hq, rfl⟩; exact ⟨q, hq, rfl⟩

theorem frImg_compact (O u v : Plane) {R : Set (ℝ × ℝ)} (hR : IsCompact R) : IsCompact (frImg O u v R) := by
  rw [frImg_eq_image]
  exact hR.image (by fun_prop)

theorem frImg_closed (O u v : Plane) {R : Set (ℝ × ℝ)} (hR : IsCompact R) : IsClosed (frImg O u v R) :=
  (frImg_compact O u v hR).isClosed

theorem frImg_convex {O u v : Plane} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) {R : Set (ℝ × ℝ)}
    (hR : Convex ℝ R) : Convex ℝ (frImg O u v R) := by
  intro z1 h1 z2 h2 a b ha hb hab
  rw [mem_frImg_iff hu hv huv] at h1 h2 ⊢
  have e : a • z1 + b • z2 - O = a • (z1 - O) + b • (z2 - O) := by
    have : a • z1 + b • z2 - O = a • (z1 - O) + b • (z2 - O) + (a + b - 1) • O := by module
    rw [this, hab, sub_self, zero_smul, add_zero]
  have := hR h1 h2 ha hb hab
  convert this using 1
  rw [e]
  refine Prod.ext ?_ ?_
  · simp only [inner_add_left, inner_smul_left, Prod.smul_fst, Prod.fst_add, smul_eq_mul, RCLike.conj_to_real]
  · simp only [inner_add_left, inner_smul_left, Prod.smul_snd, Prod.snd_add, smul_eq_mul, RCLike.conj_to_real]

theorem trap_le_corners {c B H α β γ r : ℝ} (hc : 0 ≤ c) (hH : 0 < H) (hB : 0 < B - 2 * H * c)
    (h0 : γ ≤ r) (h1 : α * B + γ ≤ r) (h2 : α * (B - H * c) + β * H + γ ≤ r) (h3 : α * (H * c) + β * H + γ ≤ r)
    {x y : ℝ} (hy0 : 0 ≤ y) (hyH : y ≤ H) (hl : y * c ≤ x) (hr : x ≤ B - y * c) : α * x + β * y + γ ≤ r := by
  have hD : 0 < B - 2 * y * c := by nlinarith [mul_nonneg hc (sub_nonneg.mpr hyH)]
  have hσ : 0 ≤ x - y * c := by linarith
  have hDσ : 0 ≤ (B - 2 * y * c) - (x - y * c) := by linarith
  have key : H * (B - 2 * y * c) * (r - (α * x + β * y + γ)) =
      (H - y) * ((B - 2 * y * c) - (x - y * c)) * (r - γ) +
      y * ((B - 2 * y * c) - (x - y * c)) * (r - (α * (H * c) + β * H + γ)) +
      (H - y) * (x - y * c) * (r - (α * B + γ)) +
      y * (x - y * c) * (r - (α * (B - H * c) + β * H + γ)) := by ring
  have t1 : 0 ≤ (H - y) * ((B - 2 * y * c) - (x - y * c)) * (r - γ) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hyH) hDσ) (sub_nonneg.mpr h0)
  have t2 : 0 ≤ y * ((B - 2 * y * c) - (x - y * c)) * (r - (α * (H * c) + β * H + γ)) :=
    mul_nonneg (mul_nonneg hy0 hDσ) (sub_nonneg.mpr h3)
  have t3 : 0 ≤ (H - y) * (x - y * c) * (r - (α * B + γ)) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hyH) hσ) (sub_nonneg.mpr h1)
  have t4 : 0 ≤ y * (x - y * c) * (r - (α * (B - H * c) + β * H + γ)) :=
    mul_nonneg (mul_nonneg hy0 hσ) (sub_nonneg.mpr h2)
  have hpos : 0 < H * (B - 2 * y * c) := mul_pos hH hD
  have : 0 ≤ H * (B - 2 * y * c) * (r - (α * x + β * y + γ)) := by rw [key]; linarith
  have := (mul_nonneg_iff_of_pos_left hpos).mp this
  linarith

theorem frImg_trap_subset {O u v m : Plane} {c B H r : ℝ} (hc : 0 ≤ c) (hH : 0 < H) (hB : 0 < B - 2 * H * c)
    (h0 : ⟪m, O⟫ ≤ r) (h1 : ⟪m, O + B • u⟫ ≤ r) (h2 : ⟪m, O + (B - H * c) • u + H • v⟫ ≤ r)
    (h3 : ⟪m, O + (H * c) • u + H • v⟫ ≤ r) :
    frImg O u v (trapCoords c B H) ⊆ {z | ⟪m, z⟫ ≤ r} := by
  rintro z ⟨⟨x, y⟩, ⟨hy0, hyH, hl, hr⟩, rfl⟩
  show ⟪m, O + x • u + y • v⟫ ≤ r
  simp only [inner_add_right, inner_smul_right] at h1 h2 h3 ⊢
  have := trap_le_corners (c := c) (B := B) (H := H) (α := ⟪m, u⟫) (β := ⟪m, v⟫) (γ := ⟪m, O⟫) (r := r) hc hH hB
    h0 (by linarith) (by linarith) (by linarith) hy0 hyH hl hr
  linarith

theorem frImg_trap_subset_ge {O u v m : Plane} {c B H r : ℝ} (hc : 0 ≤ c) (hH : 0 < H) (hB : 0 < B - 2 * H * c)
    (h0 : r ≤ ⟪m, O⟫) (h1 : r ≤ ⟪m, O + B • u⟫) (h2 : r ≤ ⟪m, O + (B - H * c) • u + H • v⟫)
    (h3 : r ≤ ⟪m, O + (H * c) • u + H • v⟫) :
    frImg O u v (trapCoords c B H) ⊆ {z | r ≤ ⟪m, z⟫} := by
  have := frImg_trap_subset (O := O) (u := u) (v := v) (m := -m) (c := c) (B := B) (H := H) (r := -r) hc hH hB
    (by rw [inner_neg_left]; linarith) (by rw [inner_neg_left]; linarith) (by rw [inner_neg_left]; linarith)
    (by rw [inner_neg_left]; linarith)
  intro z hz
  have := this hz
  simp only [Set.mem_setOf_eq, inner_neg_left] at this ⊢
  linarith

end Erdos634.Draft.Wk56
