import Mathlib
import Erdos634.Draft.GlueCut

/-!
# Beeson map, batch 30a: the gluing lemma behind printed Lemma 40 (1206.2229v4 / Beeson-Rosu 2607.23453v2) -- generic part

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229v4, Lemmas 40, 55; Theorem 37), Beeson-Rosu (Lemma 40 "trisector decomposition",
Theorem 41), Zhang (gluing along a line, `GlueCut`), Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

What is proved (no tiling theory, pure plane geometry + the existing `RegionDissection` tools):

* `exists_hull3`, `mem_hull3`: barycentric description of `convexHull {A,B,C}`.
* `cevian_union`: for `E = (1-t) A + t C`, `0 < t < 1`: `conv{A,B,E} ∪ conv{E,B,C} = conv{A,B,C}`.
* `glue_cevian`: **the exact gluing lemma needed**.  A `CongruentDissection M` of `EBC` and a `CongruentDissection N` of `ABE` with the same
  model, `E` on the open segment `AC`, give a `CongruentDissection (M+N)` of `ABC` (via `GlueCut.glueByLine`, `unionCongruentRegion` and the
  exit map `toCongruentDissection`).  The separating line is `BE`: an affine functional `f` with `f B = f E = 0`, `0 ≤ f A`.
-/

namespace Erdos634.Draft.BeesonMap30a

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.GlueCut

theorem mem_hull3 {A B C : Plane} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) :
    a • A + b • B + c • C ∈ convexHull ℝ ({A, B, C} : Set Plane) := by
  have := (convex_convexHull ℝ ({A, B, C} : Set Plane)).sum_mem (t := Finset.univ) (w := ![a, b, c])
    (z := ![A, B, C]) (by intro i _; fin_cases i <;> simp [ha, hb, hc])
    (by simpa [Fin.sum_univ_three] using h)
    (by intro i _; apply subset_convexHull; fin_cases i <;> simp)
  simpa [Fin.sum_univ_three] using this

theorem exists_hull3 {A B C x : Plane} (hx : x ∈ convexHull ℝ ({A, B, C} : Set Plane)) :
    ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧ x = a • A + b • B + c • C := by
  rw [convexHull_insert (by simp), convexHull_pair] at hx
  obtain ⟨p, hp, q, hq, hxq⟩ := mem_convexJoin.mp hx
  rw [Set.mem_singleton_iff] at hp
  subst hp
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hxq
  obtain ⟨r, s, hr, hs, hrs, rfl⟩ := hq
  refine ⟨u, v * r, v * s, hu, mul_nonneg hv hr, mul_nonneg hv hs, ?_, ?_⟩
  · have : v * r + v * s = v := by rw [← mul_add, hrs, mul_one]
    linarith
  · module

theorem cevian_union {A B C E : Plane} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hE : E = (1 - t) • A + t • C) :
    convexHull ℝ ({A, B, E} : Set Plane) ∪ convexHull ℝ ({E, B, C} : Set Plane)
      = convexHull ℝ ({A, B, C} : Set Plane) := by
  subst hE
  have h1t : 0 < 1 - t := by linarith
  have hEmem : (1 - t) • A + t • C ∈ convexHull ℝ ({A, B, C} : Set Plane) := by
    have := mem_hull3 (A := A) (B := B) (C := C) (a := 1 - t) (b := 0) (c := t) h1t.le le_rfl ht0.le (by ring)
    simpa using this
  apply Set.Subset.antisymm
  · apply Set.union_subset
    · apply convexHull_min _ (convex_convexHull ℝ _)
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact subset_convexHull ℝ _ (by simp)
      · exact subset_convexHull ℝ _ (by simp)
      · exact hEmem
    · apply convexHull_min _ (convex_convexHull ℝ _)
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact hEmem
      · exact subset_convexHull ℝ _ (by simp)
      · exact subset_convexHull ℝ _ (by simp)
  · intro x hx
    obtain ⟨a, b, c, ha, hb, hc, hs, rfl⟩ := exists_hull3 hx
    by_cases hcase : c * (1 - t) ≤ a * t
    · left
      have hle : c * (1 - t) / t ≤ a := by rw [div_le_iff₀ ht0]; linarith
      have key := mem_hull3 (A := A) (B := B) (C := (1 - t) • A + t • C) (a := a - c * (1 - t) / t) (b := b)
        (c := c / t) (by linarith) hb (div_nonneg hc ht0.le)
        (by
          have e : a - c * (1 - t) / t + b + c / t = a + b + c := by field_simp; ring
          linarith)
      convert key using 1
      match_scalars <;> field_simp <;> ring
    · right
      push_neg at hcase
      have hw2 : 0 ≤ c - a * t / (1 - t) := by
        rw [sub_nonneg, div_le_iff₀ h1t]; linarith
      have key := mem_hull3 (A := (1 - t) • A + t • C) (B := B) (C := C) (a := a / (1 - t)) (b := b)
        (c := c - a * t / (1 - t)) (div_nonneg ha h1t.le) hb hw2
        (by
          have : a / (1 - t) - a * t / (1 - t) = a := by field_simp
          linarith)
      convert key using 1
      match_scalars <;> field_simp <;> ring

theorem hull_le_zero (S : Set Plane) (f : Plane →ᵃ[ℝ] ℝ) (h : ∀ x ∈ S, f x ≤ 0) :
    ∀ x ∈ convexHull ℝ S, f x ≤ 0 := by
  have hconv : Convex ℝ (f ⁻¹' Set.Iic 0) := (convex_Iic (0 : ℝ)).affine_preimage f
  have hsub : S ⊆ f ⁻¹' Set.Iic 0 := fun x hx => h x hx
  exact fun x hx => convexHull_min hsub hconv hx

/-- **The exact gluing lemma of printed Lemma 40 / Lemma 55.**  A `CongruentDissection` of `EBC` and one of `ABE` (same model), with `E` on the
open segment `AC`, glue to a `CongruentDissection` of `ABC`. -/
theorem glue_cevian {M N : ℕ} (C1 : CongruentDissection M) (C2 : CongruentDissection N)
    (hmodel : C1.model = C2.model) {A B C E : Plane} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hE : E = (1 - t) • A + t • C) (T : Tri) (hT : T.carrier = convexHull ℝ ({A, B, C} : Set Plane))
    (h1 : C1.target.carrier = convexHull ℝ ({E, B, C} : Set Plane))
    (h2 : C2.target.carrier = convexHull ℝ ({A, B, E} : Set Plane))
    (f : Plane →ᵃ[ℝ] ℝ) (hf : f.linear ≠ 0) (hfB : f B = 0) (hfE : f E = 0) (hfA : 0 ≤ f A) :
    ∃ D : CongruentDissection (M + N), D.target = T ∧ D.model = C1.model := by
  have hline : f E = (1 - t) * f A + t * f C := by
    have e1 : E = AffineMap.lineMap A C t := by rw [hE, AffineMap.lineMap_apply_module]
    rw [e1, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]; simp [smul_eq_mul]
  have hfC : f C ≤ 0 := by
    by_contra hpos
    push_neg at hpos
    have := mul_pos ht0 hpos
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - t) hfA]
  have hneg1 : ∀ x ∈ C1.toRegion.region, f x ≤ 0 := by
    show ∀ x ∈ C1.target.carrier, f x ≤ 0
    rw [h1]
    apply hull_le_zero
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> simp [hfE, hfB, hfC]
  have hpos2 : ∀ x ∈ C2.toRegion.region, 0 ≤ f x := by
    show ∀ x ∈ C2.target.carrier, 0 ≤ f x
    rw [h2]
    apply hull_subset_halfplane
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> simp [hfE, hfB, hfA]
  have hreg : (glueByLine C1.toRegion C2.toRegion hmodel f hf hneg1 hpos2).region = T.carrier := by
    rw [glueByLine_region, hT, ← cevian_union ht0 ht1 hE, Set.union_comm]
    show C2.target.carrier ∪ C1.target.carrier = _
    rw [h1, h2]
  exact ⟨(glueByLine C1.toRegion C2.toRegion hmodel f hf hneg1 hpos2).toCongruentDissection T hreg,
    rfl, rfl⟩

end Erdos634.Draft.BeesonMap30a
