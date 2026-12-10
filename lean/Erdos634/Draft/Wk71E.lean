import Mathlib
import Erdos634.Draft.Wk71D

/-!
# Wk71E: the generic strip decomposition, labelled (item 15e, atom G4)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Math. 140 (1995) 79-94, Lemma 2.2 (ii), (iii): cutting the legs into `n` equal parts); `LaczL22.strip_chart'`, `trap_strips` (this project): the labelled form.

`strip_chart'_LD`, `trap_strips_LD`: the generic strip construction, carrying a defect function.  The "long top" case is a hypothesis `base` giving a `CLD R` of the chart trapezoid with the defect `dB A' w' d' tau'`
(`dB` is any function of the chart `(A', w', d')` and the top ratio); the conclusion is a `CLD R` of the trapezoid with the defect `sum_{i < n} dB (strip i)`, `n` positive, strip `i` being the trapezoid
of the re-chart `(A + (i/n) d, L_i w, d/n)`, `L_i = 1 + (tau - 1) i / n`.  The two uses: `dB = [A+w] - [A + tau w + d]` (telescoping, case (ii)) and `dB = 0` (case (iii)).
Control: `trap_strips_LD_n` (the number of strips is positive).
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.Draft.Wk36 Erdos634.CertCoord Erdos634.Draft.Wk43
  Erdos634.Draft.Wk58 Erdos634.LaczL22 Erdos634.Realizable Erdos634.Draft.Wk71

namespace Erdos634.Draft.Wk71

/-- the left ratio `L_i = 1 + (tau - 1) i / n` of the `i`-th strip -/
def Lq (τq : ℚ) (n i : ℕ) : ℚ := 1 + (τq - 1) * i / n

theorem strip_chart'_LD (R : RTri) (A w d : Plane) (h : w 0 * d 1 - w 1 * d 0 ≠ 0) (W Dd : ℚ)
    (hW : 0 < W) (hD : 0 < Dd) (hw : inner ℝ w w = (W : ℝ) ^ 2) (hd : inner ℝ d d = (Dd : ℝ) ^ 2)
    (cosv κ : ℚ) (hκ : 0 < κ) (hwd : inner ℝ w d = (W : ℝ) * Dd * (cosv : ℝ))
    (τfun : ℚ → ℚ → ℚ)
    (hscale : ∀ (W Dd : ℚ) (n : ℕ) (L : ℚ), 0 < n → 0 < L → 0 < W → 0 < Dd →
      τfun (L * W) (Dd / n) - 1 = (τfun W Dd - 1) / (n * L))
    (dB : Plane → Plane → Plane → ℝ → Plane → ℤ)
    (base : ∀ (A' w' d' : Plane) (h' : w' 0 * d' 1 - w' 1 * d' 0 ≠ 0) (W' Dd' : ℚ), 0 < W' → 0 < Dd' →
      inner ℝ w' w' = (W' : ℝ) ^ 2 → inner ℝ d' d' = (Dd' : ℝ) ^ 2 →
      inner ℝ w' d' = (W' : ℝ) * Dd' * (cosv : ℝ) → Dd' * κ < W' → 0 < τfun W' Dd' →
      CLD R (chartEquiv A' w' d' h' '' trapSet ((τfun W' Dd' : ℚ) : ℝ)) (dB A' w' d' ((τfun W' Dd' : ℚ) : ℝ)))
    (τq : ℚ) (hτ : τq = τfun W Dd) (n i : ℕ) (hn : 0 < n) (hi : i < n)
    (hcase : Dd * κ < n * min 1 τq * W) :
    CLD R (chartEquiv A w d h '' stripSet (τq : ℝ) n i)
      (dB (A + ((i : ℝ) / n) • d) (((Lq τq n i : ℚ) : ℝ) • w) ((1 / (n : ℝ)) • d)
        ((τfun (Lq τq n i * W) (Dd / n) : ℚ) : ℝ)) := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hx0 : (0 : ℚ) ≤ (i : ℚ) / n := by positivity
  have hx1 : (i : ℚ) / n ≤ 1 := by
    rw [div_le_one hn']; exact_mod_cast hi.le
  set L : ℚ := Lq τq n i with hLdef0
  have hLdef : L = 1 + (τq - 1) * i / n := rfl
  have hLx : L = 1 + (τq - 1) * ((i : ℚ) / n) := by rw [hLdef]; ring
  have hm1 : min 1 τq ≤ 1 := min_le_left _ _
  have hm2 : min 1 τq ≤ τq := min_le_right _ _
  have hLm : min 1 τq ≤ L := by
    rw [hLx]
    nlinarith [mul_nonneg hx0 (sub_nonneg.2 hm2), mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 hm1)]
  have hmpos : 0 < min 1 τq := lt_min one_pos (by
    by_contra hneg
    push_neg at hneg
    have : min 1 τq ≤ 0 := le_trans (min_le_right _ _) hneg
    have h1 : n * min 1 τq * W ≤ 0 := by
      have : n * min 1 τq ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn'.le (by linarith)
      nlinarith
    have : 0 < Dd * κ := mul_pos hD hκ
    linarith)
  have hL : 0 < L := lt_of_lt_of_le hmpos hLm
  have hdet : ((L : ℝ) • w) 0 * ((1 / (n : ℝ)) • d) 1 - ((L : ℝ) • w) 1 * ((1 / (n : ℝ)) • d) 0 ≠ 0 := by
    have e : ((L : ℝ) • w) 0 * ((1 / (n : ℝ)) • d) 1 - ((L : ℝ) • w) 1 * ((1 / (n : ℝ)) • d) 0
        = ((L : ℝ) * (1 / n)) * (w 0 * d 1 - w 1 * d 0) := by
      simp only [PiLp.smul_apply, smul_eq_mul]; ring
    rw [e]
    have : (0 : ℝ) < (L : ℝ) * (1 / n) := by
      have : (0 : ℝ) < L := by exact_mod_cast hL
      have : (0 : ℝ) < n := by exact_mod_cast hn
      positivity
    exact mul_ne_zero this.ne' h
  have hWi : 0 < L * W := mul_pos hL hW
  have hDi : 0 < Dd / n := by positivity
  have hw' : inner ℝ ((L : ℝ) • w) ((L : ℝ) • w) = ((L * W : ℚ) : ℝ) ^ 2 := by
    simp only [real_inner_smul_left, real_inner_smul_right, hw]; push_cast; ring
  have hd' : inner ℝ ((1 / (n : ℝ)) • d) ((1 / (n : ℝ)) • d) = ((Dd / n : ℚ) : ℝ) ^ 2 := by
    simp only [real_inner_smul_left, real_inner_smul_right, hd]; push_cast; ring
  have hwd' : inner ℝ ((L : ℝ) • w) ((1 / (n : ℝ)) • d)
      = ((L * W : ℚ) : ℝ) * ((Dd / n : ℚ) : ℝ) * (cosv : ℝ) := by
    simp only [real_inner_smul_left, real_inner_smul_right, hwd]; push_cast; ring
  have hc1 : Dd / n * κ < (L * W) := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hn']
    have : (n : ℚ) * min 1 τq * W ≤ n * L * W := by
      have h1 : (n : ℚ) * min 1 τq ≤ n * L := mul_le_mul_of_nonneg_left hLm hn'.le
      nlinarith
    nlinarith
  have hrel : τfun (L * W) (Dd / n) - 1 = (τq - 1) / (n * L) := by
    rw [hτ]; exact hscale W Dd n L hn hL hW hD
  have hτi : 0 < τfun (L * W) (Dd / n) := by
    have hx1' : ((i : ℚ) + 1) / n ≤ 1 := by
      rw [div_le_one hn']; exact_mod_cast hi
    have hx0' : (0 : ℚ) ≤ ((i : ℚ) + 1) / n := by positivity
    have hL1 : L + (τq - 1) / n = 1 + (τq - 1) * (((i : ℚ) + 1) / n) := by
      rw [hLx]; field_simp; ring
    have hL1m : min 1 τq ≤ L + (τq - 1) / n := by
      rw [hL1]
      nlinarith [mul_nonneg hx0' (sub_nonneg.2 hm2), mul_nonneg (sub_nonneg.2 hx1') (sub_nonneg.2 hm1)]
    have hmul : τfun (L * W) (Dd / n) * L = L + (τq - 1) / n := by
      have e : τfun (L * W) (Dd / n) = 1 + (τq - 1) / (n * L) := by linarith
      rw [e]; field_simp
    have : 0 < τfun (L * W) (Dd / n) * L := by rw [hmul]; exact lt_of_lt_of_le hmpos hL1m
    exact pos_of_mul_pos_left this hL.le
  have key := base (A + ((i : ℝ) / n) • d) ((L : ℝ) • w) ((1 / (n : ℝ)) • d) hdet (L * W) (Dd / n)
    hWi hDi hw' hd' hwd' hc1 hτi
  rw [strip_image' A w d h τq (τfun (L * W) (Dd / n)) n i hn L hL hLdef hrel hdet]
  exact key

/-- **the generic strip decomposition, labelled.**  The defect is the sum of the strip defects. -/
theorem trap_strips_LD (R : RTri) (A w d : Plane) (h : w 0 * d 1 - w 1 * d 0 ≠ 0) (W Dd : ℚ)
    (hW : 0 < W) (hD : 0 < Dd) (hw : inner ℝ w w = (W : ℝ) ^ 2) (hd : inner ℝ d d = (Dd : ℝ) ^ 2)
    (cosv κ : ℚ) (hκ : 0 < κ) (hwd : inner ℝ w d = (W : ℝ) * Dd * (cosv : ℝ))
    (τfun : ℚ → ℚ → ℚ)
    (hscale : ∀ (W Dd : ℚ) (n : ℕ) (L : ℚ), 0 < n → 0 < L → 0 < W → 0 < Dd →
      τfun (L * W) (Dd / n) - 1 = (τfun W Dd - 1) / (n * L))
    (dB : Plane → Plane → Plane → ℝ → Plane → ℤ)
    (base : ∀ (A' w' d' : Plane) (h' : w' 0 * d' 1 - w' 1 * d' 0 ≠ 0) (W' Dd' : ℚ), 0 < W' → 0 < Dd' →
      inner ℝ w' w' = (W' : ℝ) ^ 2 → inner ℝ d' d' = (Dd' : ℝ) ^ 2 →
      inner ℝ w' d' = (W' : ℝ) * Dd' * (cosv : ℝ) → Dd' * κ < W' → 0 < τfun W' Dd' →
      CLD R (chartEquiv A' w' d' h' '' trapSet ((τfun W' Dd' : ℚ) : ℝ)) (dB A' w' d' ((τfun W' Dd' : ℚ) : ℝ)))
    (τq : ℚ) (hτ : τq = τfun W Dd) (hτpos : 0 < τq) :
    ∃ n : ℕ, 0 < n ∧ CLD R (chartEquiv A w d h '' trapSet (τq : ℝ))
      (fun X => ∑ i ∈ Finset.range n, dB (A + ((i : ℝ) / n) • d) (((Lq τq n i : ℚ) : ℝ) • w) ((1 / (n : ℝ)) • d)
        ((τfun (Lq τq n i * W) (Dd / n) : ℚ) : ℝ) X) := by
  have hmpos : 0 < min 1 τq := lt_min one_pos hτpos
  have hden : 0 < min 1 τq * W := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (Dd * κ / (min 1 τq * W))
  set n : ℕ := N + 1 with hndef
  have hn : 0 < n := Nat.succ_pos N
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hcase : Dd * κ < n * min 1 τq * W := by
    have h1 : Dd * κ / (min 1 τq * W) < n := by
      have : (N : ℚ) ≤ n := by rw [hndef]; push_cast; linarith
      linarith
    rw [div_lt_iff₀ hden] at h1
    nlinarith
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨n, hn, ?_⟩
  have step : ∀ m : ℕ, 1 ≤ m → m ≤ n → CLD R (chartEquiv A w d h '' prefSet (τq : ℝ) n m)
      (fun X => ∑ i ∈ Finset.range m, dB (A + ((i : ℝ) / n) • d) (((Lq τq n i : ℚ) : ℝ) • w) ((1 / (n : ℝ)) • d)
        ((τfun (Lq τq n i * W) (Dd / n) : ℚ) : ℝ) X) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro hmn
      have : prefSet (τq : ℝ) n 1 = stripSet (τq : ℝ) n 0 := by
        ext z; simp [prefSet, stripSet]
      rw [this]
      have := strip_chart'_LD R A w d h W Dd hW hD hw hd cosv κ hκ hwd τfun hscale dB base τq hτ n 0 hn hn hcase
      refine CLD.congr_d this (fun X => ?_)
      simp
    | succ m hm ih =>
      intro hmn
      have ih' := ih (by omega)
      have hs := strip_chart'_LD R A w d h W Dd hW hD hw hd cosv κ hκ hwd τfun hscale dB base τq hτ n m hn
        (by omega) hcase
      have hset : prefSet (τq : ℝ) n (m + 1) = prefSet (τq : ℝ) n m ∪ stripSet (τq : ℝ) n m := by
        ext z
        simp only [prefSet, stripSet, Set.mem_union, Set.mem_setOf_eq]
        push_cast
        constructor
        · rintro ⟨h1, h2, h3, h4⟩
          by_cases hz : z 1 ≤ (m : ℝ) / n
          · exact Or.inl ⟨h1, hz, h3, h4⟩
          · push_neg at hz
            exact Or.inr ⟨hz.le, h2, h3, h4⟩
        · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
          · refine ⟨h1, ?_, h3, h4⟩
            have : (m : ℝ) / n ≤ ((m : ℝ) + 1) / n := by gcongr; linarith
            linarith
          · refine ⟨?_, h2, h3, h4⟩
            have : (0 : ℝ) ≤ (m : ℝ) / n := by positivity
            linarith
      rw [hset]
      have hu := cld_chart_union ih' hs (sepY ((m : ℝ) / n) (fun z hz => hz.2.1) (fun z hz => hz.1))
      refine CLD.congr_d hu (fun X => ?_)
      rw [Finset.sum_range_succ]
  have := step n (by omega) le_rfl
  have hfin : prefSet (τq : ℝ) n n = trapSet (τq : ℝ) := by
    ext z
    simp only [prefSet, trapSet, Set.mem_setOf_eq]
    rw [div_self hnR.ne']
  rwa [hfin] at this

/-- control: the number of strips is positive (`n = 0` would make the strip heights `i/0`) -/
theorem trap_strips_LD_n (R : RTri) (A w d : Plane) (h : w 0 * d 1 - w 1 * d 0 ≠ 0) (W Dd : ℚ)
    (hW : 0 < W) (hD : 0 < Dd) (hw : inner ℝ w w = (W : ℝ) ^ 2) (hd : inner ℝ d d = (Dd : ℝ) ^ 2)
    (cosv κ : ℚ) (hκ : 0 < κ) (hwd : inner ℝ w d = (W : ℝ) * Dd * (cosv : ℝ))
    (τfun : ℚ → ℚ → ℚ)
    (hscale : ∀ (W Dd : ℚ) (n : ℕ) (L : ℚ), 0 < n → 0 < L → 0 < W → 0 < Dd →
      τfun (L * W) (Dd / n) - 1 = (τfun W Dd - 1) / (n * L))
    (dB : Plane → Plane → Plane → ℝ → Plane → ℤ)
    (base : ∀ (A' w' d' : Plane) (h' : w' 0 * d' 1 - w' 1 * d' 0 ≠ 0) (W' Dd' : ℚ), 0 < W' → 0 < Dd' →
      inner ℝ w' w' = (W' : ℝ) ^ 2 → inner ℝ d' d' = (Dd' : ℝ) ^ 2 →
      inner ℝ w' d' = (W' : ℝ) * Dd' * (cosv : ℝ) → Dd' * κ < W' → 0 < τfun W' Dd' →
      CLD R (chartEquiv A' w' d' h' '' trapSet ((τfun W' Dd' : ℚ) : ℝ)) (dB A' w' d' ((τfun W' Dd' : ℚ) : ℝ)))
    (τq : ℚ) (hτ : τq = τfun W Dd) (hτpos : 0 < τq) :
    ∃ n : ℕ, 0 < n :=
  (trap_strips_LD R A w d h W Dd hW hD hw hd cosv κ hκ hwd τfun hscale dB base τq hτ hτpos).imp (fun _ h => h.1)

#print axioms Erdos634.Draft.Wk71.strip_chart'_LD
#print axioms Erdos634.Draft.Wk71.trap_strips_LD

end Erdos634.Draft.Wk71
