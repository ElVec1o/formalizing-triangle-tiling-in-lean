import Mathlib
import Erdos634.Draft.LaczFormal1990O

/-!
# Laczkovich, DCG 48 (2012), Lemma 3.9 (B4), part P: the conjugate tiles of a rectangle dissection

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), p.291; DCG 48 (2012), Lemma 3.9), Beeson-Zhang.
`conj_rect_tiles`: a `RegionDissection` of `[0,W]x[0,H]` whose tile corners are `iota(c)` (`iota : F -> R`) with common `|det|`
has a conjugate `RegionDissection` (corners `psi(c)`, same index set) whose tiles have disjoint interiors and lie in the
signed rectangle `RectI (psi W) (psi H)`.  (Moment method of `H1hCT.conj_dissection`, target = two triangles; the sign is
fixed by the area moment, `mom_identity`.)
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Laczkovich.L1990M Erdos634.Laczkovich.L1990N
  Erdos634.Laczkovich.L1990O MeasureTheory Erdos634.KMoment Erdos634.H1hCT Erdos634.RegionDissection
  Erdos634.KConj

namespace Erdos634.Laczkovich.L1990P

theorem tile_aedisjoint {N : ℕ} (R : RegionDissection N) {i j : Fin N} (hij : i ≠ j) :
    AEDisjoint volume (R.tile i).carrier (R.tile j).carrier := by
  have hsub : (R.tile i).carrier ∩ (R.tile j).carrier ⊆
      frontier (R.tile i).carrier ∪ frontier (R.tile j).carrier := by
    rintro x ⟨hxi, hxj⟩
    by_cases h1 : x ∈ interior (R.tile i).carrier
    · by_cases h2 : x ∈ interior (R.tile j).carrier
      · exact absurd h2 (Set.disjoint_left.mp (R.interiors_disjoint hij) h1)
      · exact Or.inr ⟨subset_closure hxj, h2⟩
    · exact Or.inl ⟨subset_closure hxi, h1⟩
  exact measure_mono_null hsub (measure_union_null (R.tile i).volume_frontier (R.tile j).volume_frontier)

theorem region_integral_sum {N : ℕ} (R : RegionDissection N) {h : Plane → ℝ} (hh : Continuous h) :
    ∑ i, ∫ x in (R.tile i).carrier, h x = ∫ x in R.region, h x := by
  rw [← R.covers, integral_iUnion_ae (fun i => (R.tile i).nullMeasurableSet)
    (fun i j hij => tile_aedisjoint R hij), tsum_fintype]
  exact hh.continuousOn.integrableOn_compact (isCompact_iUnion fun i => (R.tile i).isCompact)

theorem union_integral {A B : Tri} (hn : volume (A.carrier ∩ B.carrier) = 0) {h : Plane → ℝ}
    (hh : Continuous h) : ∫ x in A.carrier ∪ B.carrier, h x = (∫ x in A.carrier, h x) + ∫ x in B.carrier, h x :=
  setIntegral_union₀ hn (B.nullMeasurableSet) (hh.continuousOn.integrableOn_compact A.isCompact)
    (hh.continuousOn.integrableOn_compact B.isCompact)


theorem ind_nonneg' (S : Set Plane) (x : Plane) : 0 ≤ S.indicator (1 : Plane → ℝ) x :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) x

theorem ae_to_tiles {N : ℕ} (tile : Fin N → Tri) (A B : Tri) (hn : volume (A.carrier ∩ B.carrier) = 0)
    (hae : ∀ᵐ x, ∑ i, (tile i).carrier.indicator (1 : Plane → ℝ) x
      = A.carrier.indicator 1 x + B.carrier.indicator 1 x) :
    (∀ i, (tile i).carrier ⊆ A.carrier ∪ B.carrier) ∧
      Pairwise fun i j => Disjoint (interior (tile i).carrier) (interior (tile j).carrier) := by
  have hbad : volume {x | ¬ (∑ i, (tile i).carrier.indicator (1 : Plane → ℝ) x
      = A.carrier.indicator 1 x + B.carrier.indicator 1 x)} = 0 := ae_iff.mp hae
  refine ⟨fun i z hz => ?_, fun i j hij => ?_⟩
  · by_contra hzn
    have hV : IsOpen (A.carrier ∪ B.carrier)ᶜ :=
      (A.isCompact.isClosed.union B.isCompact.isClosed).isOpen_compl
    have hpos := vol_pos_of (tile i) hV hzn hz
    apply ne_of_gt hpos
    refine measure_mono_null (fun y hy => ?_) hbad
    intro heq
    have hyn : y ∉ A.carrier ∪ B.carrier := hy.1
    rw [Set.indicator_of_notMem (fun h => hyn (Or.inl h)),
      Set.indicator_of_notMem (fun h => hyn (Or.inr h))] at heq
    have h1 : (tile i).carrier.indicator (1 : Plane → ℝ) y = 1 :=
      Set.indicator_of_mem (interior_subset hy.2) _
    have := Finset.single_le_sum (fun j _ => ind_nonneg' (tile j).carrier y) (Finset.mem_univ i)
    linarith
  · show Disjoint _ _
    rw [Set.disjoint_iff]
    rintro x ⟨hxi, hxj⟩
    have hW : IsOpen (interior (tile i).carrier ∩ interior (tile j).carrier) :=
      isOpen_interior.inter isOpen_interior
    have hpos : 0 < volume (interior (tile i).carrier ∩ interior (tile j).carrier) :=
      hW.measure_pos volume ⟨x, hxi, hxj⟩
    apply ne_of_gt hpos
    refine measure_mono_null (fun y hy => ?_) (measure_union_null hbad hn)
    by_cases hyAB : y ∈ A.carrier ∩ B.carrier
    · exact Or.inr hyAB
    left
    intro heq
    have hi1 : (tile i).carrier.indicator (1 : Plane → ℝ) y = 1 :=
      Set.indicator_of_mem (interior_subset hy.1) _
    have hj1 : (tile j).carrier.indicator (1 : Plane → ℝ) y = 1 :=
      Set.indicator_of_mem (interior_subset hy.2) _
    have hle : (tile i).carrier.indicator (1 : Plane → ℝ) y + (tile j).carrier.indicator (1 : Plane → ℝ) y
        ≤ ∑ k, (tile k).carrier.indicator (1 : Plane → ℝ) y := by
      rw [← Finset.sum_pair (f := fun k => (tile k).carrier.indicator (1 : Plane → ℝ) y) hij]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun k _ _ => ind_nonneg' (tile k).carrier y)
    have hT : A.carrier.indicator (1 : Plane → ℝ) y + B.carrier.indicator (1 : Plane → ℝ) y ≤ 1 := by
      by_cases ha : y ∈ A.carrier
      · have hb : y ∉ B.carrier := fun hb => hyAB ⟨ha, hb⟩
        rw [Set.indicator_of_mem ha, Set.indicator_of_notMem hb]; norm_num
      · rw [Set.indicator_of_notMem ha]
        by_cases hb : y ∈ B.carrier
        · rw [Set.indicator_of_mem hb]; norm_num
        · rw [Set.indicator_of_notMem hb]; norm_num
    linarith


variable {F : Type*} [Field F] [CharZero F]

def dA (W H : F) : Fin 3 → Fin 2 → F := ![![0, 0], ![W, 0], ![W, H]]
def dB (W H : F) : Fin 3 → Fin 2 → F := ![![0, 0], ![W, H], ![0, H]]

theorem triA_coord (φ : F →+* ℝ) (W H : F) (h : φ W * φ H ≠ 0) (k : Fin 3) (v : Fin 2) :
    (triA (φ W) (φ H) h).pts k v = φ (dA W H k v) := by
  fin_cases k <;> fin_cases v <;> simp [triA_pts, dA]

theorem triB_coord (φ : F →+* ℝ) (W H : F) (h : φ W * φ H ≠ 0) (k : Fin 3) (v : Fin 2) :
    (triB (φ W) (φ H) h).pts k v = φ (dB W H k v) := by
  fin_cases k <;> fin_cases v <;> simp [triB_pts, dB]

theorem detc_dA (W H : F) : detc (dA W H) = W * H := by simp [detc, dA]
theorem detc_dB (W H : F) : detc (dB W H) = W * H := by simp [detc, dB]

theorem conj_rect_tiles {N : ℕ} (hN : 0 < N) (R : RegionDissection N) (ι ψ : F →+* ℝ)
    (c : Fin N → Fin 3 → Fin 2 → F) (hc : ∀ i k v, (R.tile i).pts k v = ι (c i k v))
    (W H : F) (hW : 0 < ι W) (hH : 0 < ι H) (hreg : R.region = Rect (ι W) (ι H))
    (P : ℝ) (hP : ∀ i, |(R.tile i).det| = P) :
    ∃ R' : RegionDissection N, (∀ i k v, (R'.tile i).pts k v = ψ (c i k v)) ∧
      ∀ i, (R'.tile i).carrier ⊆ RectI (ψ W) (ψ H) := by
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
  refine ⟨⟨⋃ i, (tile' i).carrier, tile', rfl, hdisj⟩, fun i k v => conjTri_pts ψ (c i) (hd i) k v,
    fun i => ?_⟩
  exact (hsub i).trans (corners_subset _ _ hψab)

end Erdos634.Laczkovich.L1990P
