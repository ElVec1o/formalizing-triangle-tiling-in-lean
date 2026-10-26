import Erdos634.Draft.L95CGenKit

/-!
# L95C Glue: gluing lemma for stacked strips (Stage C1, strip case CE > DC, 2026-10-26)

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) 79-94, Lemma 2.2(ii) strip subdivision), Beeson, Beeson-Zhang, Zhang, Roșu, Paliy, Herdt, Mihaletzky.
Stated once, proved once: a finite family of piece families `S k j` (strip `k`, piece `j`), where strip `k` lies in the horizontal band `a k <= y <= a (k+1)` (`a` monotone) and each
strip's own pieces have pairwise disjoint interiors, has pairwise disjoint interiors as a whole (`glue_strips`), and its union is the union of the strip unions
(`glue_union`).  Translated copies are obtained from `L95CMirror.tiling_image` with the translation homeomorphism `Homeomorph.addRight`.
-/

namespace Erdos634.L95C

open Erdos634.Geometry Erdos634.CertCoord Erdos634.CertGeom Erdos634.L95C.Gen

/-- Sets on two sides of a horizontal line have disjoint interiors. -/
theorem horiz_sep_interior {S S' : Set Plane} (c : ℝ) (h1 : ∀ x ∈ S, x 1 ≤ c) (h2 : ∀ x ∈ S', c ≤ x 1) :
    Disjoint (interior S) (interior S') := by
  have hne : ((0:ℝ), c).1 ≠ ((1:ℝ), c).1 ∨ ((0:ℝ), c).2 ≠ ((1:ℝ), c).2 := Or.inl (by norm_num)
  have hf : ∀ v : Plane, lineFun 0 c 1 c v = v 1 - c := by
    intro v; simp [lineFun_apply]
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have hxS := interior_subset hx1
  have hxS' := interior_subset hx2
  have hxc : x 1 = c := le_antisymm (h1 x hxS) (h2 x hxS')
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx1)
  set g : Plane →ᵃ[ℝ] ℝ := AffineMap.const ℝ Plane 0 - lineFun 0 c 1 c with hg
  have hglin : g.linear ≠ 0 := by
    intro hcon
    apply lineFun_linear_ne_zero (px := 0) (py := c) (qx := 1) (qy := c) (Or.inl (by norm_num))
    have : (AffineMap.const ℝ Plane (0:ℝ)).linear - (lineFun 0 c 1 c).linear = 0 := hcon
    have hzero : (AffineMap.const ℝ Plane (0:ℝ)).linear = 0 := rfl
    rw [hzero, zero_sub, neg_eq_zero] at this
    exact this
  have hgx : g x = 0 := by
    have : g x = 0 - lineFun 0 c 1 c x := rfl
    rw [this, hf, hxc]; ring
  obtain ⟨y, hy, hyneg⟩ := Erdos634.Geometry.exists_neg_near_of_affine_zero g hglin hgx hr
  have hyS := hball hy
  have : c < y 1 := by
    have hgy : g y = 0 - lineFun 0 c 1 c y := rfl
    rw [hgy, hf] at hyneg
    linarith
  exact absurd (h1 y hyS) (not_le.mpr this)

/-- **Gluing lemma.**  Strip `k` lies in the band `a k <= y <= a (k+1)`; inside each strip the pieces are interior-disjoint; then all pieces are. -/
theorem glue_strips {n : ℕ} {ι : Type*} (a : ℕ → ℝ) (ha : Monotone a) (S : Fin n → ι → Set Plane)
    (hband : ∀ (k : Fin n) (j : ι), ∀ x ∈ S k j, a k ≤ x 1 ∧ x 1 ≤ a (k + 1))
    (hin : ∀ k : Fin n, Pairwise fun i j => Disjoint (interior (S k i)) (interior (S k j))) :
    Pairwise fun u v : Fin n × ι => Disjoint (interior (S u.1 u.2)) (interior (S v.1 v.2)) := by
  intro u v huv
  obtain ⟨k, i⟩ := u
  obtain ⟨l, j⟩ := v
  simp only
  by_cases hkl : k = l
  · subst hkl
    have : i ≠ j := fun h => huv (by rw [h])
    exact hin k this
  · rcases lt_or_gt_of_ne hkl with h | h
    · have hk1 : (k : ℕ) + 1 ≤ l := h
      exact horiz_sep_interior (a (k + 1)) (fun x hx => (hband k i x hx).2)
        (fun x hx => le_trans (ha hk1) (hband l j x hx).1)
    · have hl1 : (l : ℕ) + 1 ≤ k := h
      exact (horiz_sep_interior (a (l + 1)) (fun x hx => (hband l j x hx).2)
        (fun x hx => le_trans (ha hl1) (hband k i x hx).1)).symm

theorem glue_union {n : ℕ} {ι : Type*} (S : Fin n → ι → Set Plane) (K : Fin n → Set Plane)
    (hcov : ∀ k, (⋃ j, S k j) = K k) :
    (⋃ u : Fin n × ι, S u.1 u.2) = ⋃ k, K k := by
  ext x
  simp only [Set.mem_iUnion, Prod.exists]
  constructor
  · rintro ⟨k, j, h⟩; exact ⟨k, by rw [← hcov k]; exact Set.mem_iUnion.mpr ⟨j, h⟩⟩
  · rintro ⟨k, h⟩
    rw [← hcov k] at h
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h
    exact ⟨k, j, hj⟩

end Erdos634.L95C
#print axioms Erdos634.L95C.glue_strips
