import Mathlib
import Erdos634.Draft.LaczFormal23X
import Erdos634.Draft.KConjAe
import Erdos634.Draft.LaczFormalDM140T51f4

/-!
# Laczkovich, Discrete Math. 140 (1995) Thm 5.1, ingredient C3: the conjugate of a dissection of a TRIANGLE into tiles of varying areas

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Lemma 12, pp.289-290; DM 140 (1995) Thm 5.1), Beeson-Zhang.

`conj_tri_full_S` is the triangle analogue of `L23X.conj_rect_full_S`: for tiles with areas `iota(p_i)` (`p_i` in the field `F`, all
`psi(p_i)` of one sign), and a TRIANGLE target `T` with coordinates in `F`, the `psi`-images of the tiles form a `RegionDissection`
of the `psi`-image triangle `conjTri psi d`.  The moment identity is `mom_tri_S` (single target triangle, total area `D`);
moment determinacy is `KMoment.ae_zero_of_moments`; the dissection is assembled by the a.e. indicator argument (`KConj.dissectionOfAe`).
Witness: `conj_tri_witness` (one-tile dissection of `(0,0),(1,0),(0,1)` over the field `Q`, `iota = psi` the cast; hypotheses all discharged, in `LaczFormalDM140T51f6`).
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Laczkovich.L1990M Erdos634.Laczkovich.L1990N
  Erdos634.Laczkovich.L1990O MeasureTheory Erdos634.KMoment Erdos634.H1hCT Erdos634.RegionDissection
  Erdos634.KConj Erdos634.Laczkovich.L1990P Erdos634.Laczkovich.L23J

namespace Erdos634.Draft.LaczFormal.T51f5

variable {F : Type*} [Field F] [CharZero F]

theorem mom_tri_S {N : ℕ} (hN : 0 < N) (ψ : F →+* ℝ)
    (c : Fin N → Fin 3 → Fin 2 → F) (d : Fin 3 → Fin 2 → F) (p : Fin N → F) (D : F)
    (hrel : ∀ i, detc (c i) = p i ∨ detc (c i) = -p i) (hD : D ≠ 0)
    (hψ : (∀ i, 0 < ψ (p i)) ∨ (∀ i, ψ (p i) < 0))
    (hE : ∀ i j : ℕ, ∑ t, p t * Λ (Qm (c t) i j) = D * Λ (Qm d i j)) :
    ∀ i j : ℕ, (∑ t, |ψ (detc (c t))| * ψ (Λ (Qm (c t) i j))) = |ψ D| * ψ (Λ (Qm d i j)) := by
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
  have hsumP : ∑ t, p t = D := by linear_combination 2 * h00
  have hψsum : ∑ t, ψ (p t) = ψ D := by
    have := congrArg ψ hsumP
    simpa [map_sum] using this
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
  simp only [map_mul, map_sum] at hE'
  simp only [habs, habsD]
  calc ∑ t, σ * ψ (p t) * ψ (Λ (Qm (c t) i j)) = σ * ∑ t, ψ (p t) * ψ (Λ (Qm (c t) i j)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun t _ => by ring)
    _ = σ * (ψ D * ψ (Λ (Qm d i j))) := by rw [hE']
    _ = σ * ψ D * ψ (Λ (Qm d i j)) := by ring

theorem conj_tri_full_S {N : ℕ} (hN : 0 < N) (R : RegionDissection N) (ι ψ : F →+* ℝ)
    (c : Fin N → Fin 3 → Fin 2 → F) (hc : ∀ i k v, (R.tile i).pts k v = ι (c i k v))
    (T : Tri) (d : Fin 3 → Fin 2 → F) (hd : ∀ k v, T.pts k v = ι (d k v)) (hreg : R.region = T.carrier)
    (p : Fin N → F) (hp : ∀ i, ι (p i) = |(R.tile i).det|)
    (hψ : (∀ i, 0 < ψ (p i)) ∨ (∀ i, ψ (p i) < 0)) :
    ∃ R' : RegionDissection N, (∀ i k v, (R'.tile i).pts k v = ψ (c i k v)) ∧
      R'.region = (conjTri ψ d (detc_ne_of_coords ι T d hd)).carrier := by
  classical
  have hdT : detc d ≠ 0 := detc_ne_of_coords ι T d hd
  have hdc : ∀ i, detc (c i) ≠ 0 := fun i => detc_ne_of_coords ι _ _ (hc i)
  have hrel : ∀ i, detc (c i) = p i ∨ detc (c i) = -p i := by
    intro i
    have hpnn : (0 : ℝ) ≤ ι (p i) := by rw [hp i]; exact abs_nonneg _
    have h1 : |ι (detc (c i))| = ι (p i) := by rw [← det_of_coords ι _ _ (hc i), hp i]
    rcases (abs_eq hpnn).mp h1 with h | h
    · exact Or.inl (ι.injective h)
    · exact Or.inr (ι.injective (by rw [h, map_neg]))
  obtain ⟨D, hDrel, hD⟩ : ∃ D : F, (detc d = D ∨ detc d = -D) ∧ ι D = |T.det| := by
    by_cases h : 0 ≤ ι (detc d)
    · exact ⟨detc d, Or.inl rfl, by rw [det_of_coords ι T d hd, abs_of_nonneg h]⟩
    · refine ⟨-detc d, Or.inr (by ring), ?_⟩
      rw [det_of_coords ι T d hd, abs_of_neg (not_le.mp h), map_neg]
  have hD0 : D ≠ 0 := by
    rintro rfl; rcases hDrel with h | h <;> exact hdT (by simpa using h)
  have hmono : ∀ i j : ℕ, Continuous (fun x : Plane => (x 0) ^ i * (x 1) ^ j) := fun i j =>
    ((cont_coord 0).pow i).mul ((cont_coord 1).pow j)
  have hF : ∀ i j : ℕ, ∑ t, p t * Λ (Qm (c t) i j) = D * Λ (Qm d i j) := by
    intro i j
    have h1 := region_integral_sum R (hmono i j)
    rw [hreg] at h1
    simp only [integral_of_coords ι _ _ (hc _), integral_of_coords ι T d hd] at h1
    have hdi : ∀ t, |ι (detc (c t))| = ι (p t) := fun t => by
      rw [← det_of_coords ι _ _ (hc t)]; exact (hp t).symm
    have hdD : |ι (detc d)| = ι D := by
      rw [← det_of_coords ι T d hd]; exact hD.symm
    simp only [hdi, hdD] at h1
    apply ι.injective
    simp only [map_mul, map_sum]
    exact h1
  have hmom := mom_tri_S hN ψ c d p D hrel hD0 hψ hF
  set T' := conjTri ψ d hdT with hT'
  let tile' : Fin N → Tri := fun i => conjTri ψ (c i) (hdc i)
  have hdet' : |ψ (detc d)| = |ψ D| := by
    rcases hDrel with h | h <;> simp [h]
  have hint : ∀ i j : ℕ, ∑ t, ∫ x in (tile' t).carrier, (x 0) ^ i * (x 1) ^ j =
      ∫ x in T'.carrier, (x 0) ^ i * (x 1) ^ j := by
    intro i j
    simp only [tile', integral_of_coords ψ _ _ (conjTri_pts ψ _ _),
      integral_of_coords ψ T' d (conjTri_pts ψ d hdT), hdet']
    exact hmom i j
  let U : Fin N ⊕ Unit → Set Plane := Sum.elim (fun t => (tile' t).carrier) (fun _ => T'.carrier)
  let cc : Fin N ⊕ Unit → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)
  have hU : ∀ k, IsCompact (U k) := by
    rintro (t | b)
    · exact (tile' t).isCompact
    · exact T'.isCompact
  have hm : ∀ i j : ℕ, ∑ k, cc k * ∫ x in U k, (x 0) ^ i * (x 1) ^ j = 0 := by
    intro i j
    rw [Fintype.sum_sum_type]
    simp only [U, cc, Sum.elim_inl, Sum.elim_inr, one_mul, neg_one_mul, Finset.univ_unique, Finset.sum_singleton]
    linarith [hint i j]
  have hae : ∀ᵐ x, ∑ t, (tile' t).carrier.indicator (1 : Plane → ℝ) x = T'.carrier.indicator 1 x := by
    filter_upwards [ae_zero_of_moments cc hU hm] with x hx
    rw [comb, Fintype.sum_sum_type] at hx
    simp only [U, cc, Sum.elim_inl, Sum.elim_inr, one_mul, neg_one_mul, Finset.univ_unique, Finset.sum_singleton] at hx
    linarith
  let D' := dissectionOfAe tile' T' hN hae
  exact ⟨⟨T'.carrier, tile', D'.covers, D'.interiors_disjoint⟩, fun i k v => conjTri_pts ψ (c i) (hdc i) k v, rfl⟩

end Erdos634.Draft.LaczFormal.T51f5
