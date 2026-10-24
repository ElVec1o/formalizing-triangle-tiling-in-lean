import Mathlib
import Erdos634.Draft.LaczFormal1990K
import Erdos634.Draft.LaczFormal1990N
import Erdos634.Draft.H1hCT
import Erdos634.Draft.KConjAe

/-!
# Laczkovich, DCG 48 (2012), Lemma 3.9 (B4), part O: the conjugate of a rectangle dissection, algebraic and set-theoretic core

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (DCG 48 (2012), Lemma 3.9; Combinatorica 10 (1990), p.291), Beeson-Zhang.
`rect_eq_union` (a rectangle is the union of two a.e.-disjoint triangles), `inter_null`, `corners_subset`, `RectI`,
`mom_identity` (the signed-moment identity transported by a field embedding, with the sign fixed by the area moment).
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Laczkovich.L1990M Erdos634.Laczkovich.L1990N MeasureTheory Erdos634.KMoment

namespace Erdos634.Laczkovich.L1990O

theorem convex_ge (c0 c1 r : ℝ) : Convex ℝ {z : Plane | r ≤ c0 * z 0 + c1 * z 1} := by
  intro x hx y hy s t hs ht hst
  simp only [Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at *
  have h3 : r = s * r + t * r := by rw [← add_mul, hst, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left hx hs, mul_le_mul_of_nonneg_left hy ht]

theorem det3_A (a b : ℝ) (h : a * b ≠ 0) : det3 0 0 a 0 a b ≠ 0 := by simpa [det3] using h
theorem det3_B (a b : ℝ) (h : a * b ≠ 0) : det3 0 0 a b 0 b ≠ 0 := by simpa [det3] using h

noncomputable def triA (a b : ℝ) (h : a * b ≠ 0) : Tri := mkTri 0 0 a 0 a b (det3_A a b h)
noncomputable def triB (a b : ℝ) (h : a * b ≠ 0) : Tri := mkTri 0 0 a b 0 b (det3_B a b h)

/-- points of the corner set. -/
theorem triA_pts (a b : ℝ) (h : a * b ≠ 0) :
    (triA a b h).pts = ![mkPt 0 0, mkPt a 0, mkPt a b] := rfl
theorem triB_pts (a b : ℝ) (h : a * b ≠ 0) :
    (triB a b h).pts = ![mkPt 0 0, mkPt a b, mkPt 0 b] := rfl

/-- the (signed) rectangle with corners `0` and `(a,b)`. -/
def RectI (a b : ℝ) : Set Plane :=
  {z | 0 ≤ a * z 0 ∧ a * z 0 ≤ a * a ∧ 0 ≤ b * z 1 ∧ b * z 1 ≤ b * b}

theorem convex_RectI (a b : ℝ) : Convex ℝ (RectI a b) := by
  have := (convex_ge a 0 0).inter ((convex_ge (-a) 0 (-(a*a))).inter
    ((convex_ge 0 b 0).inter (convex_ge 0 (-b) (-(b*b)))))
  convert this using 1
  ext z
  simp only [RectI, Set.mem_setOf_eq, Set.mem_inter_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩; refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem mem_carrier_of_three (T : Tri) {w0 w1 w2 : ℝ} (h0 : 0 ≤ w0) (h1 : 0 ≤ w1) (h2 : 0 ≤ w2)
    (hs : w0 + w1 + w2 = 1) : w0 • T.pts 0 + w1 • T.pts 1 + w2 • T.pts 2 ∈ T.carrier := by
  have := (convex_convexHull ℝ (Set.range T.pts)).sum_mem (t := Finset.univ) (w := ![w0, w1, w2])
    (z := T.pts) (by intro i _; fin_cases i <;> simp [h0, h1, h2])
    (by simpa [Fin.sum_univ_three] using hs) (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩)
  simpa [Fin.sum_univ_three] using this

theorem corners_subset (a b : ℝ) (h : a * b ≠ 0) :
    (triA a b h).carrier ∪ (triB a b h).carrier ⊆ RectI a b := by
  have key : ∀ T : Tri, (∀ l, T.pts l ∈ RectI a b) → T.carrier ⊆ RectI a b := fun T hT =>
    convexHull_min (by rintro _ ⟨l, rfl⟩; exact hT l) (convex_RectI a b)
  have ha : a ≠ 0 := left_ne_zero_of_mul h
  have hb : b ≠ 0 := right_ne_zero_of_mul h
  have ha2 : 0 ≤ a * a := mul_self_nonneg a
  have hb2 : 0 ≤ b * b := mul_self_nonneg b
  rintro z (hz | hz)
  · refine key _ (fun l => ?_) hz
    fin_cases l <;> simp [triA_pts, RectI, ha2, hb2]
  · refine key _ (fun l => ?_) hz
    fin_cases l <;> simp [triB_pts, RectI, ha2, hb2]

theorem inter_null (a b : ℝ) (h : a * b ≠ 0) :
    volume ((triA a b h).carrier ∩ (triB a b h).carrier) = 0 := by
  have ha : a ≠ 0 := left_ne_zero_of_mul h
  have hb : b ≠ 0 := right_ne_zero_of_mul h
  have hab2 : 0 < (a * b) ^ 2 := by positivity
  have hA : (triA a b h).carrier ⊆ {z : Plane | 0 ≤ (a * b * b) * z 0 + (-(a * b * a)) * z 1} :=
    convexHull_min (by
      rintro _ ⟨l, rfl⟩
      fin_cases l <;> simp [triA_pts] <;> nlinarith) (convex_ge _ _ _)
  have hB : (triB a b h).carrier ⊆ {z : Plane | 0 ≤ (-(a * b * b)) * z 0 + (a * b * a) * z 1} :=
    convexHull_min (by
      rintro _ ⟨l, rfl⟩
      fin_cases l <;> simp [triB_pts] <;> nlinarith) (convex_ge _ _ _)
  have hw : (mkPt a b : Plane) ≠ 0 := by
    intro h0
    have := congrArg (fun p : Plane => p 0) h0
    simp at this; exact ha this
  refine measure_mono_null ?_ (Erdos634.Laczkovich.L1990K.line_null (a := (0 : Plane)) hw)
  rintro z ⟨hz1, hz2⟩
  have e1 := hA hz1
  have e2 := hB hz2
  simp only [Set.mem_setOf_eq] at e1 e2 ⊢
  have : (a * b) * (b * z 0 - a * z 1) = 0 := by nlinarith
  have h0 := (mul_eq_zero.mp this).resolve_left h
  simp [cross]
  linarith


theorem rect_subset_union (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a * b ≠ 0) :
    Rect a b ⊆ (triA a b h).carrier ∪ (triB a b h).carrier := by
  rintro z ⟨h0, h1, h2, h3⟩
  have e0 : 0 ≤ z 0 / a := by positivity
  have e1 : z 0 / a ≤ 1 := by rw [div_le_one ha]; exact h1
  have e2 : 0 ≤ z 1 / b := by positivity
  have e3 : z 1 / b ≤ 1 := by rw [div_le_one hb]; exact h3
  by_cases hc : z 1 / b ≤ z 0 / a
  · left
    have := mem_carrier_of_three (triA a b h) (w0 := 1 - z 0 / a) (w1 := z 0 / a - z 1 / b) (w2 := z 1 / b)
      (by linarith) (by linarith) e2 (by ring)
    convert this using 1
    simp only [triA_pts]
    ext l; fin_cases l <;> simp <;> field_simp <;> ring
  · right
    push Not at hc
    have := mem_carrier_of_three (triB a b h) (w0 := 1 - z 1 / b) (w1 := z 0 / a) (w2 := z 1 / b - z 0 / a)
      (by linarith) e0 (by linarith) (by ring)
    convert this using 1
    simp only [triB_pts]
    ext l; fin_cases l <;> simp <;> field_simp <;> ring


theorem RectI_eq_Rect (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : RectI a b = Rect a b := by
  ext z
  simp only [RectI, Rect, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem rect_eq_union (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a * b ≠ 0) :
    Rect a b = (triA a b h).carrier ∪ (triB a b h).carrier :=
  Set.Subset.antisymm (rect_subset_union a b ha hb h)
    (by rw [← RectI_eq_Rect a b ha hb]; exact corners_subset a b h)


variable {F : Type*} [Field F] [CharZero F]

theorem Lam00 (c : Fin 3 → Fin 2 → F) : Λ (Qm c 0 0) = (1 / 2 : F) := by
  have h : Qm c 0 0 = 1 := by simp [Qm]
  rw [h]
  simp [Λ, qstd, Finset.sum_range_succ]
  norm_num

theorem mom_identity {N : ℕ} (hN : 0 < N) (ψ : F →+* ℝ)
    (c : Fin N → Fin 3 → Fin 2 → F) (d1 d2 : Fin 3 → Fin 2 → F) (p D : F)
    (hrel : ∀ i, detc (c i) = p ∨ detc (c i) = -p)
    (hD : D ≠ 0)
    (hE : ∀ i j : ℕ, p * ∑ t, Λ (Qm (c t) i j) = D * (Λ (Qm d1 i j) + Λ (Qm d2 i j))) :
    ∀ i j : ℕ, (∑ t, |ψ (detc (c t))| * ψ (Λ (Qm (c t) i j))) =
      |ψ D| * (ψ (Λ (Qm d1 i j)) + ψ (Λ (Qm d2 i j))) := by
  intro i j
  have h00 := hE 0 0
  simp only [Lam00, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h00
  have hpN : p * N = 2 * D := by
    have : p * ((N : F) * (1 / 2)) = D * (1 / 2 + 1 / 2) := h00
    linear_combination 2 * this
  have hp0 : p ≠ 0 := by
    intro h; rw [h] at hpN; simp at hpN; exact hD hpN
  have hψp : ψ p ≠ 0 := fun h => hp0 (ψ.injective (by rw [h, map_zero]))
  have hψpN : ψ p * N = 2 * ψ D := by
    have := congrArg ψ hpN
    simpa [map_mul, map_natCast, map_ofNat] using this
  have hE' := congrArg ψ (hE i j)
  simp only [map_mul, map_sum, map_add] at hE'
  have habs : ∀ t, |ψ (detc (c t))| = |ψ p| := by
    intro t; rcases hrel t with h | h <;> simp [h]
  simp only [habs, ← Finset.mul_sum]
  set X := ∑ t, ψ (Λ (Qm (c t) i j))
  set Y := ψ (Λ (Qm d1 i j)) + ψ (Λ (Qm d2 i j))
  have hXY : X = N * Y / 2 := by
    have h1 : ψ p * X = ψ D * Y := hE'
    have h2 : ψ D = ψ p * N / 2 := by linarith
    rw [h2] at h1
    apply mul_left_cancel₀ hψp
    linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have : |ψ D| = |ψ p| * N / 2 := by
    rw [show ψ D = ψ p * N / 2 by linarith, abs_div, abs_mul, abs_of_pos hNpos]; norm_num
  rw [this, hXY]; ring

end Erdos634.Laczkovich.L1990O
