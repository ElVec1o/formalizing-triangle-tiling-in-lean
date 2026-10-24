import Mathlib
import Erdos634.Draft.LaczFormal23J

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 23 (B5), part X: the conjugate of a rectangle dissection into SIMILAR triangles

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Lemma 12, pp.289-290), Beeson-Zhang.

`conj_rect_full_S` generalizes `L23J.conj_rect_full` from tiles of one common area `P` to tiles of areas `iota(p_i)` (so `p_i = |det_i|` are
elements of `F`), under the hypothesis that all `psi(p_i)` have the same sign (the conjugate map preserves, or reverses, the orientation of
every tile: this is automatic when the conjugate corner angles must sum to `pi`, see part Y).  The moment identity is `mom_identity_S`.
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Laczkovich.L1990M Erdos634.Laczkovich.L1990N
  Erdos634.Laczkovich.L1990O MeasureTheory Erdos634.KMoment Erdos634.H1hCT Erdos634.RegionDissection
  Erdos634.KConj Erdos634.Laczkovich.L1990P Erdos634.Laczkovich.L23J

namespace Erdos634.Laczkovich.L23X

variable {F : Type*} [Field F] [CharZero F]

theorem mom_identity_S {N : ℕ} (hN : 0 < N) (ψ : F →+* ℝ)
    (c : Fin N → Fin 3 → Fin 2 → F) (d1 d2 : Fin 3 → Fin 2 → F) (p : Fin N → F) (D : F)
    (hrel : ∀ i, detc (c i) = p i ∨ detc (c i) = -p i) (hD : D ≠ 0)
    (hψ : (∀ i, 0 < ψ (p i)) ∨ (∀ i, ψ (p i) < 0))
    (hE : ∀ i j : ℕ, ∑ t, p t * Λ (Qm (c t) i j) = D * (Λ (Qm d1 i j) + Λ (Qm d2 i j))) :
    ∀ i j : ℕ, (∑ t, |ψ (detc (c t))| * ψ (Λ (Qm (c t) i j))) =
      |ψ D| * (ψ (Λ (Qm d1 i j)) + ψ (Λ (Qm d2 i j))) := by
  intro i j
  obtain ⟨σ, hσ, hσp⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ t, |ψ (p t)| = σ * ψ (p t) := by
    rcases hψ with h | h
    · exact ⟨1, Or.inl rfl, fun t => by rw [abs_of_pos (h t)]; ring⟩
    · exact ⟨-1, Or.inr rfl, fun t => by rw [abs_of_neg (h t)]; ring⟩
  have habs : ∀ t, |ψ (detc (c t))| = σ * ψ (p t) := by
    intro t
    rw [← hσp t]
    rcases hrel t with h | h <;> simp [h]
  have h00 := hE 0 0
  simp only [Erdos634.Laczkovich.L1990O.Lam00, ← Finset.sum_mul] at h00
  have hsumP : ∑ t, p t = 2 * D := by linear_combination 2 * h00
  have hψsum : ∑ t, ψ (p t) = 2 * ψ D := by
    have := congrArg ψ hsumP
    simpa [map_sum, map_mul, map_ofNat] using this
  have hnonneg : 0 ≤ σ * ψ D := by
    have : σ * (∑ t, ψ (p t)) = ∑ t, |ψ (p t)| := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun t _ => (hσp t).symm)
    have h2 : 0 ≤ ∑ t, |ψ (p t)| := Finset.sum_nonneg (fun t _ => abs_nonneg _)
    rw [hψsum] at this
    nlinarith
  have habsD : |ψ D| = σ * ψ D := by
    rcases hσ with h | h
    · rw [h] at hnonneg ⊢; simpa using abs_of_nonneg (by simpa using hnonneg : 0 ≤ ψ D)
    · rw [h] at hnonneg ⊢
      have : ψ D ≤ 0 := by linarith
      rw [abs_of_nonpos this]; ring
  have hE' := congrArg ψ (hE i j)
  simp only [map_mul, map_sum, map_add] at hE'
  simp only [habs, habsD]
  calc ∑ t, σ * ψ (p t) * ψ (Λ (Qm (c t) i j)) = σ * ∑ t, ψ (p t) * ψ (Λ (Qm (c t) i j)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun t _ => by ring)
    _ = σ * (ψ D * (ψ (Λ (Qm d1 i j)) + ψ (Λ (Qm d2 i j)))) := by rw [hE']
    _ = σ * ψ D * (ψ (Λ (Qm d1 i j)) + ψ (Λ (Qm d2 i j))) := by ring

theorem conj_rect_full_S {N : ℕ} (hN : 0 < N) (R : RegionDissection N) (ι ψ : F →+* ℝ)
    (c : Fin N → Fin 3 → Fin 2 → F) (hc : ∀ i k v, (R.tile i).pts k v = ι (c i k v))
    (W H : F) (hW : 0 < ι W) (hH : 0 < ι H) (hreg : R.region = Rect (ι W) (ι H))
    (p : Fin N → F) (hp : ∀ i, ι (p i) = |(R.tile i).det|)
    (hψ : (∀ i, 0 < ψ (p i)) ∨ (∀ i, ψ (p i) < 0)) :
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
  have hrel : ∀ i, detc (c i) = p i ∨ detc (c i) = -p i := by
    intro i
    have hpnn : (0 : ℝ) ≤ ι (p i) := by rw [hp i]; exact abs_nonneg _
    have h1 : |ι (detc (c i))| = ι (p i) := by rw [← det_of_coords ι _ _ (hc i), hp i]
    rcases (abs_eq hpnn).mp h1 with h | h
    · exact Or.inl (ι.injective h)
    · exact Or.inr (ι.injective (by rw [h, map_neg]))
  have hmono : ∀ i j : ℕ, Continuous (fun x : Plane => (x 0) ^ i * (x 1) ^ j) := fun i j =>
    ((cont_coord 0).pow i).mul ((cont_coord 1).pow j)
  -- identity in F
  have hF : ∀ i j : ℕ, ∑ t, p t * Λ (Qm (c t) i j) = (W * H) * (Λ (Qm (dA W H) i j) + Λ (Qm (dB W H) i j)) := by
    intro i j
    have h1 := region_integral_sum R (hmono i j)
    rw [hreg, rect_eq_union _ _ hW hH hab, union_integral (inter_null _ _ hab) (hmono i j)] at h1
    simp only [integral_of_coords ι _ _ (hc _),
      integral_of_coords ι (triA (ι W) (ι H) hab) (dA W H) (triA_coord ι W H hab),
      integral_of_coords ι (triB (ι W) (ι H) hab) (dB W H) (triB_coord ι W H hab), detc_dA, detc_dB] at h1
    have hdi : ∀ t, |ι (detc (c t))| = ι (p t) := fun t => by
      rw [← det_of_coords ι _ _ (hc t)]; exact (hp t).symm
    simp only [hdi, map_mul] at h1
    rw [abs_of_pos (mul_pos hW hH)] at h1
    apply ι.injective
    simp only [map_mul, map_sum, map_add]
    linarith
  have hmom := mom_identity_S hN ψ c (dA W H) (dB W H) p (W * H) hrel hWH hψ hF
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



end Erdos634.Laczkovich.L23X
