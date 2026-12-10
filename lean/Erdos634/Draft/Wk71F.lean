import Mathlib
import Erdos634.Draft.Wk71E

/-!
# Wk71F: Lemma 2.2 (ii), all cases, labelled: `trap_ii_LD` (item 15e, atom G4b)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Math. 140 (1995) 79-94, Lemma 2.2 (ii); Discrete Comput. Geom. 48 (2012) 334-335), Beeson, Beeson-Zhang, Zhang; `LaczL22.trap_ii` (this project).

`trap_ii_LD`: for every `tau = tTau a b c W D > 0`, the chart trapezoid `trapSet tau` is a `CLD R` with the defect `[B = X] - [C = X]`, `B = A + w`, `C = A + tau w + d` (the two ends of the leg `BC`).
Proof: `trap_strips_LD` with the first case `trap_case1_LD` as base; the strip defects `[B_i] - [B_{i+1}]` telescope, because `C_i = B_{i+1}` (`tau_i L_i = L_{i+1}`, `(i + 1)/n`).
Control: `Lq_pos` (the strip ratios `L_i` are positive for `0 < tau`, `i <= n`); the hypothesis `0 < tau` is used there (`trap_ii_LD_needs_pos`).
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.Draft.Wk36 Erdos634.CertCoord Erdos634.Draft.Wk43
  Erdos634.Draft.Wk58 Erdos634.LaczL22 Erdos634.Realizable Erdos634.Draft.Wk71

namespace Erdos634.Draft.Wk71

theorem Lq_pos (τq : ℚ) (hτ : 0 < τq) (n i : ℕ) (hn : 0 < n) (hi : i ≤ n) : 0 < Lq τq n i := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hx0 : (0 : ℚ) ≤ (i : ℚ) / n := by positivity
  have hx1 : (i : ℚ) / n ≤ 1 := by
    rw [div_le_one hn']; exact_mod_cast hi
  have hm1 : min 1 τq ≤ 1 := min_le_left _ _
  have hm2 : min 1 τq ≤ τq := min_le_right _ _
  have hmpos : 0 < min 1 τq := lt_min one_pos hτ
  have hLx : Lq τq n i = 1 + (τq - 1) * ((i : ℚ) / n) := by unfold Lq; ring
  have : min 1 τq ≤ Lq τq n i := by
    rw [hLx]
    nlinarith [mul_nonneg hx0 (sub_nonneg.2 hm2), mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 hm1)]
  exact lt_of_lt_of_le hmpos this

theorem Lq_zero (τq : ℚ) (n : ℕ) : Lq τq n 0 = 1 := by unfold Lq; simp

theorem Lq_n (τq : ℚ) (n : ℕ) (hn : 0 < n) : Lq τq n n = τq := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold Lq; field_simp; ring

theorem Lq_succ (τq : ℚ) (n i : ℕ) (hn : 0 < n) : Lq τq n (i + 1) = Lq τq n i + (τq - 1) / n := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold Lq; push_cast; field_simp; ring

/-- **Lemma 2.2 (ii), all cases, labelled.** -/
theorem trap_ii_LD (R : RTri) (A w d : Plane) (h : w 0 * d 1 - w 1 * d 0 ≠ 0) (W Dd : ℚ)
    (hW : 0 < W) (hD : 0 < Dd) (hw : inner ℝ w w = (W : ℝ) ^ 2) (hd : inner ℝ d d = (Dd : ℝ) ^ 2)
    (hwd : inner ℝ w d = (W : ℝ) * Dd * (R.cos1 : ℝ)) (τq : ℚ)
    (hτ : τq = tTau R.a R.b R.c W Dd) (hτpos : 0 < τq) :
    CLD R (chartEquiv A w d h '' trapSet (τq : ℝ)) (dd (A + w) (A + (τq : ℝ) • w + d)) := by
  have ha := R.pa
  have hc := R.pc
  obtain ⟨n, hn, key⟩ := trap_strips_LD R A w d h W Dd hW hD hw hd R.cos1 (R.c / R.a) (by positivity) hwd
    (tTau R.a R.b R.c)
    (fun W Dd n L hn hL hW hD => tTau_strip R.a R.b R.c W Dd ha hc hW n hn L hL)
    (fun A w d τ => dd (A + w) (A + τ • w + d))
    (fun A' w' d' h' W' Dd' hW' hD' hw' hd' hwd' hcase' _ => by
      refine trap_case1_LD R A' w' d' h' W' Dd' hW' hD' hw' hd' hwd' ?_
      have h1 := hcase'
      rw [← mul_div_assoc, div_lt_iff₀ ha] at h1
      exact h1)
    τq hτ hτpos
  refine CLD.congr_d key (fun X => ?_)
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  -- the strip defect is `[B_i] - [B_{i+1}]`
  set B : ℕ → Plane := fun i => A + ((Lq τq n i : ℚ) : ℝ) • w + ((i : ℝ) / n) • d with hB
  have hterm : ∀ i ∈ Finset.range n, dd (A + ((i : ℝ) / n) • d + ((Lq τq n i : ℚ) : ℝ) • w)
      (A + ((i : ℝ) / n) • d + ((tTau R.a R.b R.c (Lq τq n i * W) (Dd / n) : ℚ) : ℝ) • (((Lq τq n i : ℚ) : ℝ) • w)
        + (1 / (n : ℝ)) • d) X = ind (B i) X - ind (B (i + 1)) X := by
    intro i hi
    have hi' : i < n := Finset.mem_range.mp hi
    have hL := Lq_pos τq hτpos n i hn hi'.le
    have hrel := tTau_strip R.a R.b R.c W Dd ha hc hW n hn (Lq τq n i) hL
    rw [← hτ] at hrel
    have hmul : tTau R.a R.b R.c (Lq τq n i * W) (Dd / n) * Lq τq n i = Lq τq n (i + 1) := by
      rw [Lq_succ τq n i hn]
      have e : tTau R.a R.b R.c (Lq τq n i * W) (Dd / n) = 1 + (τq - 1) / (n * Lq τq n i) := by linarith
      rw [e]
      have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
      have hL' : Lq τq n i ≠ 0 := hL.ne'
      field_simp
    have hmulR : ((tTau R.a R.b R.c (Lq τq n i * W) (Dd / n) : ℚ) : ℝ) * ((Lq τq n i : ℚ) : ℝ) =
        ((Lq τq n (i + 1) : ℚ) : ℝ) := by exact_mod_cast hmul
    have p1 : A + ((i : ℝ) / n) • d + ((Lq τq n i : ℚ) : ℝ) • w = B i := by
      simp only [hB]; abel
    have p2 : A + ((i : ℝ) / n) • d + ((tTau R.a R.b R.c (Lq τq n i * W) (Dd / n) : ℚ) : ℝ) • (((Lq τq n i : ℚ) : ℝ) • w)
        + (1 / (n : ℝ)) • d = B (i + 1) := by
      simp only [hB, smul_smul, hmulR]
      have : ((i : ℝ) / n) • d + (1 / (n : ℝ)) • d = (((i + 1 : ℕ) : ℝ) / n) • d := by
        rw [← add_smul]; congr 1; push_cast; ring
      calc A + ((i : ℝ) / n) • d + ((Lq τq n (i + 1) : ℚ) : ℝ) • w + (1 / (n : ℝ)) • d
          = A + ((Lq τq n (i + 1) : ℚ) : ℝ) • w + (((i : ℝ) / n) • d + (1 / (n : ℝ)) • d) := by abel
        _ = _ := by rw [this]
    rw [p1, p2]; rfl
  have e1 : (∑ i ∈ Finset.range n, dd (A + ((i : ℝ) / n) • d + ((Lq τq n i : ℚ) : ℝ) • w)
      (A + ((i : ℝ) / n) • d + ((tTau R.a R.b R.c (Lq τq n i * W) (Dd / n) : ℚ) : ℝ) • (((Lq τq n i : ℚ) : ℝ) • w)
        + (1 / (n : ℝ)) • d) X) = ∑ i ∈ Finset.range n, (ind (B i) X - ind (B (i + 1)) X) :=
    Finset.sum_congr rfl hterm
  have e2 := Finset.sum_range_sub' (fun i => ind (B i) X) n
  have hB0 : B 0 = A + w := by
    simp only [hB, Lq_zero]; simp
  have hBn : B n = A + (τq : ℝ) • w + d := by
    simp only [hB, Lq_n τq n hn]
    rw [div_self hnR, one_smul]
  show (∑ i ∈ Finset.range n, dd (A + ((i : ℝ) / n) • d + ((Lq τq n i : ℚ) : ℝ) • w)
      (A + ((i : ℝ) / n) • d + ((tTau R.a R.b R.c (Lq τq n i * W) (Dd / n) : ℚ) : ℝ) • (((Lq τq n i : ℚ) : ℝ) • w)
        + (1 / (n : ℝ)) • d) X) = dd (A + w) (A + (τq : ℝ) • w + d) X
  rw [e1, e2]
  unfold dd
  rw [← hB0, ← hBn]

/-- control: without `0 < tau` the strip ratios `L_i` need not be positive (`tau = -1`, `n = 1`, `i = 1`: `L_1 = tau`) -/
theorem trap_ii_LD_needs_pos : ¬ (0 < Lq (-1) 1 1) := by
  unfold Lq; norm_num

#print axioms Erdos634.Draft.Wk71.trap_ii_LD

end Erdos634.Draft.Wk71
