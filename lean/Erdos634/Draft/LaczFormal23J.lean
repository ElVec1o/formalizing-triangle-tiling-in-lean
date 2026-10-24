import Mathlib
import Erdos634.Draft.LaczFormal1990P
import Erdos634.Draft.KConjAe

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 23 (B5), part J: the conjugate of a rectangle dissection is a dissection of the conjugate rectangle

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Lemma 12, p.289-290), Beeson-Zhang.

`conj_rect_full` is `L1990P.conj_rect_tiles` (same proof, copied) with the stronger conclusion `R'.region = RectI (psi W) (psi H)`:
the conjugate tiles not only lie in the conjugate rectangle with disjoint interiors, they cover it (a point of the signed rectangle
outside the union has a neighbourhood inside one of the two triangles `triA`, `triB`, where the a.e. identity of the indicators fails).
`rectI_subset_union` is `RectI a b = triA a b u triB a b` for all nonzero `a, b` (the printed positive case is `L1990O.rect_subset_union`).
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Laczkovich.L1990M Erdos634.Laczkovich.L1990N
  Erdos634.Laczkovich.L1990O MeasureTheory Erdos634.KMoment Erdos634.H1hCT Erdos634.RegionDissection
  Erdos634.KConj Erdos634.Laczkovich.L1990P

namespace Erdos634.Laczkovich.L23J

theorem rectI_subset_union (a b : ℝ) (h : a * b ≠ 0) :
    RectI a b ⊆ (triA a b h).carrier ∪ (triB a b h).carrier := by
  have ha : a ≠ 0 := left_ne_zero_of_mul h
  have hb : b ≠ 0 := right_ne_zero_of_mul h
  have ha2 : 0 < a * a := mul_self_pos.mpr ha
  have hb2 : 0 < b * b := mul_self_pos.mpr hb
  rintro z ⟨h0, h1, h2, h3⟩
  have e0 : 0 ≤ z 0 / a := by
    have : z 0 / a = a * z 0 / (a * a) := by field_simp
    rw [this]; positivity
  have e1 : z 0 / a ≤ 1 := by
    have : z 0 / a = a * z 0 / (a * a) := by field_simp
    rw [this, div_le_one ha2]; exact h1
  have e2 : 0 ≤ z 1 / b := by
    have : z 1 / b = b * z 1 / (b * b) := by field_simp
    rw [this]; positivity
  have e3 : z 1 / b ≤ 1 := by
    have : z 1 / b = b * z 1 / (b * b) := by field_simp
    rw [this, div_le_one hb2]; exact h3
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

variable {F : Type*} [Field F] [CharZero F]

theorem conj_rect_full {N : ℕ} (hN : 0 < N) (R : RegionDissection N) (ι ψ : F →+* ℝ)
    (c : Fin N → Fin 3 → Fin 2 → F) (hc : ∀ i k v, (R.tile i).pts k v = ι (c i k v))
    (W H : F) (hW : 0 < ι W) (hH : 0 < ι H) (hreg : R.region = Rect (ι W) (ι H))
    (P : ℝ) (hP : ∀ i, |(R.tile i).det| = P) :
    ∃ R' : RegionDissection N, (∀ i k v, (R'.tile i).pts k v = ψ (c i k v)) ∧
      R'.region = RectI (ψ W) (ψ H) := by
  classical
  have hW0 : W ≠ 0 := by rintro rfl; simp at hW
  have hH0 : H ≠ 0 := by rintro rfl; simp at hH
  have hab : ι W * ι H ≠ 0 := (mul_pos hW hH).ne'
  have hψab : ψ W * ψ H ≠ 0 := mul_ne_zero (map_ne_zero_iff _ ψ.injective |>.mpr hW0)
    (map_ne_zero_iff _ ψ.injective |>.mpr hH0)
  have hd : ∀ i, detc (c i) ≠ 0 := fun i => detc_ne_of_coords ι _ _ (hc i)
  have hWH : W * H ≠ 0 := mul_ne_zero hW0 hH0
  -- the sign-normalized common determinant `p`
  obtain ⟨p, hpP, hrel⟩ : ∃ p : F, ι p = P ∧ ∀ i, detc (c i) = p ∨ detc (c i) = -p := by
    set t0 : Fin N := ⟨0, hN⟩
    have habs : ∀ i, |ι (detc (c i))| = P := fun i => by
      rw [← det_of_coords ι _ _ (hc i)]; exact hP i
    have hrel0 : ∀ i, detc (c i) = detc (c t0) ∨ detc (c i) = -detc (c t0) := by
      intro i
      have h1 : |ι (detc (c i))| = |ι (detc (c t0))| := (habs i).trans (habs t0).symm
      rcases abs_eq_abs.mp h1 with h | h
      · exact Or.inl (ι.injective h)
      · exact Or.inr (ι.injective (by rw [h, map_neg]))
    rcases le_total 0 (ι (detc (c t0))) with hq | hq
    · refine ⟨detc (c t0), by rw [← habs t0, abs_of_nonneg hq], hrel0⟩
    · refine ⟨-detc (c t0), by rw [← habs t0, abs_of_nonpos hq, map_neg], fun i => ?_⟩
      rcases hrel0 i with h | h
      · exact Or.inr (by rw [h, neg_neg])
      · exact Or.inl h
  have hmono : ∀ i j : ℕ, Continuous (fun x : Plane => (x 0) ^ i * (x 1) ^ j) := fun i j =>
    ((cont_coord 0).pow i).mul ((cont_coord 1).pow j)
  -- identity in F
  have hF : ∀ i j : ℕ, p * ∑ t, Λ (Qm (c t) i j) = (W * H) * (Λ (Qm (dA W H) i j) + Λ (Qm (dB W H) i j)) := by
    intro i j
    have h1 := region_integral_sum R (hmono i j)
    rw [hreg, rect_eq_union _ _ hW hH hab, union_integral (inter_null _ _ hab) (hmono i j)] at h1
    simp only [integral_of_coords ι _ _ (hc _),
      integral_of_coords ι (triA (ι W) (ι H) hab) (dA W H) (triA_coord ι W H hab),
      integral_of_coords ι (triB (ι W) (ι H) hab) (dB W H) (triB_coord ι W H hab), detc_dA, detc_dB] at h1
    have hdi : ∀ t, |ι (detc (c t))| = P := fun t => by
      rw [← det_of_coords ι _ _ (hc t)]; exact hP t
    simp only [hdi, map_mul] at h1
    rw [abs_of_pos (mul_pos hW hH)] at h1
    rw [← Finset.mul_sum] at h1
    apply ι.injective
    simp only [map_mul, map_sum, map_add, hpP]
    linarith
  have hmom := mom_identity hN ψ c (dA W H) (dB W H) p (W * H) hrel hWH hF
  set A' := triA (ψ W) (ψ H) hψab with hA'
  set B' := triB (ψ W) (ψ H) hψab with hB'
  let tile' : Fin N → Tri := fun i => conjTri ψ (c i) (hd i)
  have hint : ∀ i j : ℕ, ∑ t, ∫ x in (tile' t).carrier, (x 0) ^ i * (x 1) ^ j =
      (∫ x in A'.carrier, (x 0) ^ i * (x 1) ^ j) + ∫ x in B'.carrier, (x 0) ^ i * (x 1) ^ j := by
    intro i j
    simp only [tile', integral_of_coords ψ _ _ (conjTri_pts ψ _ _),
      integral_of_coords ψ A' (dA W H) (triA_coord ψ W H hψab),
      integral_of_coords ψ B' (dB W H) (triB_coord ψ W H hψab), detc_dA, detc_dB]
    rw [hmom i j]; ring
  let U : Fin N ⊕ Bool → Set Plane := Sum.elim (fun t => (tile' t).carrier)
    (fun b => cond b A'.carrier B'.carrier)
  let cc : Fin N ⊕ Bool → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)
  have hU : ∀ k, IsCompact (U k) := by
    rintro (t | b)
    · exact (tile' t).isCompact
    · cases b
      · exact B'.isCompact
      · exact A'.isCompact
  have hm : ∀ i j : ℕ, ∑ k, cc k * ∫ x in U k, (x 0) ^ i * (x 1) ^ j = 0 := by
    intro i j
    rw [Fintype.sum_sum_type, Fintype.sum_bool]
    simp only [U, cc, Sum.elim_inl, Sum.elim_inr, one_mul, neg_one_mul, cond_true, cond_false]
    linarith [hint i j]
  have hae : ∀ᵐ x, ∑ t, (tile' t).carrier.indicator (1 : Plane → ℝ) x
      = A'.carrier.indicator 1 x + B'.carrier.indicator 1 x := by
    filter_upwards [ae_zero_of_moments cc hU hm] with x hx
    rw [comb, Fintype.sum_sum_type, Fintype.sum_bool] at hx
    simp only [U, cc, Sum.elim_inl, Sum.elim_inr, one_mul, neg_one_mul, cond_true, cond_false] at hx
    linarith
  obtain ⟨hsub, hdisj⟩ := ae_to_tiles tile' A' B' (inter_null _ _ hψab) hae
  refine ⟨⟨⋃ i, (tile' i).carrier, tile', rfl, hdisj⟩, fun i k v => conjTri_pts ψ (c i) (hd i) k v, ?_⟩
  show (⋃ i, (tile' i).carrier) = RectI (ψ W) (ψ H)
  apply Set.Subset.antisymm
  · exact Set.iUnion_subset (fun i => (hsub i).trans (corners_subset _ _ hψab))
  · -- covering: a point of RectI outside the union has a nbhd inside a triangle, where the indicators disagree
    have hbad : volume {x | ¬ (∑ i, (tile' i).carrier.indicator (1 : Plane → ℝ) x
        = A'.carrier.indicator 1 x + B'.carrier.indicator 1 x)} = 0 := ae_iff.mp hae
    intro z hz
    by_contra hzU
    have hV : IsOpen (⋃ i, (tile' i).carrier)ᶜ :=
      (isCompact_iUnion fun i => (tile' i).isCompact).isClosed.isOpen_compl
    have hzAB : z ∈ A'.carrier ∪ B'.carrier := rectI_subset_union _ _ hψab hz
    have key : ∀ T : Tri, z ∈ T.carrier → (∀ y, y ∈ T.carrier →
        1 ≤ A'.carrier.indicator (1 : Plane → ℝ) y + B'.carrier.indicator (1 : Plane → ℝ) y) → False := by
      intro T hzT hT
      have hpos := vol_pos_of T hV hzU hzT
      apply ne_of_gt hpos
      refine measure_mono_null (fun y hy => ?_) hbad
      intro heq
      have hy0 : ∑ i, (tile' i).carrier.indicator (1 : Plane → ℝ) y = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        exact Set.indicator_of_notMem (fun h => hy.1 (Set.mem_iUnion.mpr ⟨i, h⟩)) _
      have := hT y (interior_subset hy.2)
      linarith
    rcases hzAB with hzA | hzB
    · exact key A' hzA (fun y hy => by
        have h1 : A'.carrier.indicator (1 : Plane → ℝ) y = 1 := Set.indicator_of_mem hy _
        have := ind_nonneg' B'.carrier y
        linarith)
    · exact key B' hzB (fun y hy => by
        have h1 : B'.carrier.indicator (1 : Plane → ℝ) y = 1 := Set.indicator_of_mem hy _
        have := ind_nonneg' A'.carrier y
        linarith)


end Erdos634.Laczkovich.L23J
