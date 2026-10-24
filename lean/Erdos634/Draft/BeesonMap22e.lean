import Erdos634.Draft.BeesonMap22d

/-!
# Beeson map, batch 22e: I-L10.2 on a real dissection, global counting

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974 v7, Lemma 10.2), Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.  Continues 22d: the multiplicity function `mm D v = (cnt_0, cnt_1, cnt_2)` on
the non-corner tile vertices of a real `CongruentDissection` satisfies the hypotheses of `BeesonMap21c.l10_2_count`, so
`C = S + 1` holds for the real dissection.  Hypotheses (printed): `gamma = 2 alpha`, `alpha` not a rational multiple of `pi`,
target corner angles `(alpha, alpha, alpha + beta)`.
-/

open Classical
open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.BeesonMap22d

namespace Erdos634.BeesonMap22e

variable {N : ℕ}

/-- All points that are a tile vertex or a target corner. -/
noncomputable def Vall (D : CongruentDissection N) : Finset Plane :=
  (Finset.univ.image fun ij : Fin N × Fin 3 => (D.tile ij.1).pts ij.2) ∪ Finset.univ.image D.target.pts

/-- The non-corner points of `Vall`. -/
noncomputable def Vnc (D : CongruentDissection N) : Finset Plane :=
  (Vall D).filter (fun v => ¬ v ∈ Set.range D.target.pts)

/-- The multiplicity function. -/
noncomputable def mm (D : CongruentDissection N) (v : Plane) : ℕ × ℕ × ℕ :=
  (cntAt D v 0, cntAt D v 1, cntAt D v 2)

theorem model_facts (D : CongruentDissection N) (hirr : ¬ ∃ r : ℚ, mA D 0 = (r : ℝ) * Real.pi)
    (hγ : mA D 2 = 2 * mA D 0) :
    mA D 1 = Real.pi - 3 * mA D 0 ∧ mA D 0 ≠ mA D 1 ∧ mA D 0 ≠ mA D 2 ∧ mA D 1 ≠ mA D 2 := by
  have hs := mA_sum D
  have hα : 0 < mA D 0 := Erdos634.MarchFlank.cornerAngle_pos D.model 0
  have hβ : mA D 1 = Real.pi - 3 * mA D 0 := by linarith
  refine ⟨hβ, ?_, ?_, ?_⟩
  · intro h; apply hirr; refine ⟨1 / 4, ?_⟩; push_cast; linarith
  · intro h; linarith
  · intro h; apply hirr; refine ⟨1 / 5, ?_⟩; push_cast; linarith

theorem card_E (D : CongruentDissection N) (hdist : ∀ k l : Fin 3, mA D k = mA D l → k = l) (t : Fin 3) :
    (Finset.univ.filter fun ij : Fin N × Fin 3 => angIJ D ij = mA D t).card = N := by
  have := Erdos634.Geometry.congruentDissection_corner_total D hdist t
  refine Eq.trans ?_ this
  rw [Finset.card_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.card_filter]
  rfl

theorem sum_cnt_Vall (D : CongruentDissection N) (hdist : ∀ k l : Fin 3, mA D k = mA D l → k = l) (t : Fin 3) :
    ∑ v ∈ Vall D, cntAt D v t = N := by
  refine Eq.trans ?_ (card_E D hdist t)
  rw [Finset.card_eq_sum_card_fiberwise (f := fun ij : Fin N × Fin 3 => (D.tile ij.1).pts ij.2) (t := Vall D)
      (s := Finset.univ.filter fun ij : Fin N × Fin 3 => angIJ D ij = mA D t) (by intro ij _; simp [Vall])]
  apply Finset.sum_congr rfl
  intro v _
  unfold cntAt
  congr 1
  ext ij
  simp [and_comm]

theorem sum_corner (D : CongruentDissection N) (t : Fin 3) :
    ∑ v ∈ (Vall D).filter (fun v => v ∈ Set.range D.target.pts), cntAt D v t = ∑ k : Fin 3, cntAt D (D.target.pts k) t := by
  have : (Vall D).filter (fun v => v ∈ Set.range D.target.pts) = Finset.univ.image D.target.pts := by
    ext v
    simp only [Vall, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Set.mem_range]
    constructor
    · rintro ⟨_, k, hk⟩; exact ⟨k, hk⟩
    · rintro ⟨k, hk⟩; exact ⟨Or.inr ⟨k, hk⟩, k, hk⟩
  rw [this, Finset.sum_image (fun a _ b _ h => D.target.indep.injective h)]

theorem corner_cnt (D : CongruentDissection N) (hirr : ¬ ∃ r : ℚ, mA D 0 = (r : ℝ) * Real.pi)
    (hγ : mA D 2 = 2 * mA D 0) (k : Fin 3) (p q : ℤ)
    (h : tA D k = (p : ℝ) * mA D 0 + (q : ℝ) * Real.pi) :
    (cntAt D (D.target.pts k) 1 : ℤ) = q ∧
      (cntAt D (D.target.pts k) 0 : ℤ) - 3 * cntAt D (D.target.pts k) 1 + 2 * cntAt D (D.target.pts k) 2 = p := by
  obtain ⟨hβ, d01, d02, d12⟩ := model_facts D hirr hγ
  have h1 := vertA_eq D d01 d02 d12 (D.target.pts k)
  rw [vertA_corner, h] at h1
  exact cnt_unique hirr hβ hγ _ _ _ p q h1.symm

/-- **Lemma 10.2 (Beeson), on a real dissection.**  `C = S + 1` for the multiplicity function of the dissection. -/
theorem l10_2_real (D : CongruentDissection N) (hirr : ¬ ∃ r : ℚ, mA D 0 = (r : ℝ) * Real.pi)
    (hγ : mA D 2 = 2 * mA D 0)
    (hA0 : tA D 0 = mA D 0) (hA1 : tA D 1 = mA D 0) (hA2 : tA D 2 = mA D 0 + mA D 1) :
    (Finset.univ.filter fun v : ↥(Vnc D) => mm D v = (0, 2, 3)).card =
      (Finset.univ.filter fun v : ↥(Vnc D) => mm D v = (3, 1, 0)).card +
        (Finset.univ.filter fun v : ↥(Vnc D) => mm D v = (4, 2, 1)).card +
        2 * (Finset.univ.filter fun v : ↥(Vnc D) => mm D v = (6, 2, 0)).card + 1 := by
  obtain ⟨hβ, d01, d02, d12⟩ := model_facts D hirr hγ
  have hdist : ∀ k l : Fin 3, mA D k = mA D l → k = l := by
    intro k l h
    have hk3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    rcases hk3 k with rfl | rfl | rfl <;> rcases hk3 l with rfl | rfl | rfl <;>
      first
        | rfl
        | exact absurd h d01
        | exact absurd h.symm d01
        | exact absurd h d02
        | exact absurd h.symm d02
        | exact absurd h d12
        | exact absurd h.symm d12
  -- corner counts
  have c0 := corner_cnt D hirr hγ 0 1 0 (by rw [hA0]; simp)
  have c1 := corner_cnt D hirr hγ 1 1 0 (by rw [hA1]; simp)
  have c2 := corner_cnt D hirr hγ 2 (-2) 1 (by rw [hA2, hβ]; push_cast; ring)
  have hN : ∀ t, ∑ v ∈ Vnc D, cntAt D v t + ∑ k : Fin 3, cntAt D (D.target.pts k) t = N := by
    intro t
    rw [← sum_corner, add_comm]
    unfold Vnc
    rw [Finset.sum_filter_add_sum_filter_not]
    exact sum_cnt_Vall D hdist t
  have h0 := hN 0
  have h1 := hN 1
  have h2 := hN 2
  simp only [Fin.sum_univ_three] at h0 h1 h2
  refine Erdos634.BeesonMap21c.l10_2_count (V := ↥(Vnc D)) hirr (fun v => mm D v) ?_ N ?_ ?_ ?_
  · intro v
    have hv := v.2
    unfold Vnc Vall at hv
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hv
    obtain ⟨hmem, hnr⟩ := hv
    have hex : ∃ i j, (D.tile i).pts j = (v : Plane) := by
      rcases hmem with ⟨⟨i, j⟩, hij⟩ | ⟨k, hk⟩
      · exact ⟨i, j, hij⟩
      · exact absurd ⟨k, hk⟩ hnr
    have := vertA_noncorner D v hnr hex
    rw [vertA_eq D d01 d02 d12] at this
    unfold Erdos634.BeesonMap21c.angsum mm
    simp only
    rw [hβ] at this
    rw [hγ] at this
    exact this
  · have := Finset.sum_coe_sort (Vnc D) (fun v => cntAt D v 0)
    simp only [mm]
    rw [this]; omega
  · have := Finset.sum_coe_sort (Vnc D) (fun v => cntAt D v 1)
    simp only [mm]
    rw [this]; omega
  · have := Finset.sum_coe_sort (Vnc D) (fun v => cntAt D v 2)
    simp only [mm]
    rw [this]; omega

end Erdos634.BeesonMap22e

#print axioms Erdos634.BeesonMap22e.l10_2_real
