-- Draft/LaczFormalBZL7o1.lean -- ALGEBRAIC CORE of Case O (L7_NONREG_NOTES sect. 10, Thm 10.1).
-- Pure algebra: M sides w_k = r_k e^{i phi_k} (r_k > 0, phi STRICTLY increasing, phi_a < phi_b + 2 pi), a sign vector eps with both sign classes closed
-- (sum zero).  The mixed term  Mmix = sum_{j<k, eps_j != eps_k} cross(w_j, w_k)  is >= 0 (support step), and > 0 when both classes are nonempty and the
-- sides are not all parallel.  Also: the shoelace sum of the sign-changed sides equals the original minus 2*Mmix.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 48 (2012) Thm 2.1 conjugation mechanism), Beeson-Zhang (arXiv 2604.01314), Minkowski mixed area.
import Mathlib

open scoped BigOperators
open Finset Real

namespace Erdos634.Draft.LaczFormal.CaseO

/-- 2D cross product. -/
def cr (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

theorem cr_antisymm (a b : ℂ) : cr b a = - cr a b := by unfold cr; ring

structure Sorted {n : ℕ} (r phi : Fin n → ℝ) (w : Fin n → ℂ) : Prop where
  hr : ∀ k, 0 < r k
  hre : ∀ k, (w k).re = r k * Real.cos (phi k)
  him : ∀ k, (w k).im = r k * Real.sin (phi k)
  mono : StrictMono phi
  span : ∀ a b, phi a < phi b + 2 * π

/-- Prefix lemma: a sign-pattern sequence (nonneg before pi, nonpos after) with total 0 has nonneg sums on key-downward-closed subsets. -/
theorem prefix_nonneg {ι : Type*} [DecidableEq ι] (s u : Finset ι) (hu : u ⊆ s) (θ t : ι → ℝ)
    (h1 : ∀ k ∈ s, θ k ≤ π → 0 ≤ t k) (h2 : ∀ k ∈ s, π ≤ θ k → t k ≤ 0)
    (hcl : ∀ a ∈ u, ∀ b ∈ s, θ b < θ a → b ∈ u) (htot : ∑ k ∈ s, t k = 0) :
    0 ≤ ∑ k ∈ u, t k := by
  by_cases h : ∀ a ∈ u, θ a ≤ π
  · exact sum_nonneg (fun a ha => h1 a (hu ha) (h a ha))
  · push_neg at h
    obtain ⟨a, ha, hapi⟩ := h
    have hs := sum_sdiff hu (f := t)
    have hneg : ∑ k ∈ s \ u, t k ≤ 0 := by
      apply sum_nonpos
      intro b hb
      rw [mem_sdiff] at hb
      apply h2 b hb.1
      by_contra hlt
      push_neg at hlt
      exact hb.2 (hcl a ha b hb.1 (by linarith))
    linarith

variable {n : ℕ}

def tt (w : Fin n → ℂ) (j k : Fin n) : ℝ := cr (w j) (w k)

/-- the support quantity cross(w_j, X(p) - X(j)) written on cross-terms; X(p) = sum of the S_- sides with index < p. -/
def Dj (ε : Fin n → Bool) (w : Fin n → ℂ) (j : Fin n) (p : ℕ) : ℝ :=
  (∑ k, if ε k = false ∧ (k : ℕ) < p then tt w j k else 0) - ∑ k, if ε k = false ∧ (k : ℕ) < (j : ℕ) then tt w j k else 0

/-- mixed term. -/
def Mmix (ε : Fin n → Bool) (w : Fin n → ℂ) : ℝ :=
  ∑ j, ∑ k, if j < k ∧ ε j ≠ ε k then tt w j k else 0

theorem sum_cr_right (w : Fin n → ℂ) (c : Fin n → Prop) [DecidablePred c]
    (hc : ∑ k, (if c k then w k else 0) = 0) (j : Fin n) :
    ∑ k, (if c k then tt w j k else 0) = 0 := by
  have hre := congrArg Complex.re hc
  have him := congrArg Complex.im hc
  simp only [Complex.re_sum, Complex.im_sum, apply_ite Complex.re, apply_ite Complex.im,
    Complex.zero_re, Complex.zero_im] at hre him
  have : ∀ k, (if c k then tt w j k else 0) =
      (w j).re * (if c k then (w k).im else 0) - (w j).im * (if c k then (w k).re else 0) := by
    intro k; split_ifs <;> simp [tt, cr]
  simp_rw [this]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hre, him]; ring

theorem sum_cr_left (w : Fin n → ℂ) (c : Fin n → Prop) [DecidablePred c]
    (hc : ∑ k, (if c k then w k else 0) = 0) (k : Fin n) :
    ∑ j, (if c j then tt w j k else 0) = 0 := by
  have hre := congrArg Complex.re hc
  have him := congrArg Complex.im hc
  simp only [Complex.re_sum, Complex.im_sum, apply_ite Complex.re, apply_ite Complex.im,
    Complex.zero_re, Complex.zero_im] at hre him
  have : ∀ j, (if c j then tt w j k else 0) =
      (w k).im * (if c j then (w j).re else 0) - (w k).re * (if c j then (w j).im else 0) := by
    intro j; split_ifs <;> simp [tt, cr] <;> ring
  simp_rw [this]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hre, him]; ring

theorem tt_formula {r phi : Fin n → ℝ} {w : Fin n → ℂ} (hS : Sorted r phi w) (j k : Fin n) :
    tt w j k = r j * r k * Real.sin (phi k - phi j) := by
  unfold tt cr
  rw [hS.hre, hS.him, hS.hre, hS.him, Real.sin_sub]; ring

section Support
variable {r phi : Fin n → ℝ} {w : Fin n → ℂ}

theorem support (hS : Sorted r phi w) (ε : Fin n → Bool)
    (hN : ∑ k, (if ε k = false then w k else 0) = 0) (j : Fin n) (hj : ε j = true) (p : ℕ) :
    0 ≤ Dj ε w j p := by
  classical
  set Sm : Finset (Fin n) := univ.filter (fun k => ε k = false) with hSm
  have hne : ∀ k ∈ Sm, (k : ℕ) ≠ (j : ℕ) := by
    intro k hk hkj
    rw [hSm, mem_filter] at hk
    have : k = j := Fin.ext hkj
    rw [this] at hk; simp [hj] at hk
  have hpm : ∀ a b : Fin n, phi a < phi b ↔ (a : ℕ) < (b : ℕ) := by
    intro a b; rw [hS.mono.lt_iff_lt]; exact Fin.lt_def
  let θ : Fin n → ℝ := fun k => if (j : ℕ) < (k : ℕ) then phi k - phi j else phi k - phi j + 2 * π
  have hθ : ∀ k ∈ Sm, 0 < θ k ∧ θ k < 2 * π := by
    intro k hk
    have hkj := hne k hk
    have h1 := hS.span j k
    have h2 := hS.span k j
    by_cases hjk : (j : ℕ) < (k : ℕ)
    · have := (hpm j k).2 hjk
      simp only [θ, if_pos hjk]; constructor <;> linarith
    · have hkj' : (k : ℕ) < (j : ℕ) := by omega
      have := (hpm k j).2 hkj'
      simp only [θ, if_neg hjk]; constructor <;> linarith
  have ht : ∀ k ∈ Sm, tt w j k = r j * r k * Real.sin (θ k) := by
    intro k hk
    rw [tt_formula hS]
    by_cases hjk : (j : ℕ) < (k : ℕ)
    · simp only [θ, if_pos hjk]
    · simp only [θ, if_neg hjk, Real.sin_add_two_pi]
  have h1 : ∀ k ∈ Sm, θ k ≤ π → 0 ≤ tt w j k := by
    intro k hk hle
    rw [ht k hk]
    have := Real.sin_nonneg_of_nonneg_of_le_pi (hθ k hk).1.le hle
    have := hS.hr j; have := hS.hr k
    positivity
  have h2 : ∀ k ∈ Sm, π ≤ θ k → tt w j k ≤ 0 := by
    intro k hk hle
    rw [ht k hk]
    have hs : Real.sin (θ k) ≤ 0 := by
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := θ k - π) (by linarith)
        (by linarith [(hθ k hk).2, Real.pi_pos])
      rw [Real.sin_sub_pi] at this; linarith
    have := hS.hr j; have := hS.hr k
    have : 0 ≤ r j * r k := by positivity
    nlinarith
  have htot : ∑ k ∈ Sm, tt w j k = 0 := by
    rw [hSm, sum_filter]; exact sum_cr_right w (fun k => ε k = false) hN j
  by_cases hjp : (j : ℕ) ≤ p
  · have hD : Dj ε w j p = ∑ k ∈ Sm.filter (fun k : Fin n => (j : ℕ) < (k : ℕ) ∧ (k : ℕ) < p), tt w j k := by
      unfold Dj
      rw [hSm]
      simp only [filter_filter, sum_filter]
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro k _
      by_cases hk : ε k = false
      · have hkj : (k : ℕ) ≠ (j : ℕ) := by
          intro h; have : k = j := Fin.ext h
          rw [this] at hk; simp [hj] at hk
        simp only [hk, true_and]
        split_ifs <;> first | (exfalso; omega) | simp
      · simp [hk]
    rw [hD]
    apply prefix_nonneg Sm _ (filter_subset _ _) θ (tt w j) h1 h2 _ htot
    intro a ha b hb hlt
    rw [mem_filter] at ha ⊢
    refine ⟨hb, ?_⟩
    by_cases hjb : (j : ℕ) < (b : ℕ)
    · have hja := ha.2.1
      simp only [θ, if_pos hjb, if_pos hja] at hlt
      have := (hpm b a).1 (by linarith)
      exact ⟨hjb, by omega⟩
    · have hja := ha.2.1
      simp only [θ, if_neg hjb, if_pos hja] at hlt
      have := hS.span a b
      linarith
  · have hD : Dj ε w j p = ∑ k ∈ Sm.filter (fun k : Fin n => (k : ℕ) < p ∨ (j : ℕ) < (k : ℕ)), tt w j k
        - ∑ k ∈ Sm, tt w j k := by
      unfold Dj
      rw [hSm]
      simp only [filter_filter, sum_filter]
      rw [← sum_sub_distrib, ← sum_sub_distrib]
      apply sum_congr rfl
      intro k _
      by_cases hk : ε k = false
      · have hkj : (k : ℕ) ≠ (j : ℕ) := by
          intro h; have : k = j := Fin.ext h
          rw [this] at hk; simp [hj] at hk
        simp only [hk, true_and]
        split_ifs <;> first | (exfalso; omega) | simp
      · simp [hk]
    rw [hD, htot, sub_zero]
    apply prefix_nonneg Sm _ (filter_subset _ _) θ (tt w j) h1 h2 _ htot
    intro a ha b hb hlt
    rw [mem_filter] at ha ⊢
    refine ⟨hb, ?_⟩
    have hsp := hS.span a b
    by_cases hjb : (j : ℕ) < (b : ℕ)
    · exact Or.inr hjb
    · by_cases hja : (j : ℕ) < (a : ℕ)
      · simp only [θ, if_neg hjb, if_pos hja] at hlt
        linarith
      · have hap : (a : ℕ) < p := by
          rcases ha.2 with h | h
          · exact h
          · exact absurd h hja
        simp only [θ, if_neg hjb, if_neg hja] at hlt
        have := (hpm b a).1 (by linarith)
        left; omega

end Support

section Main
variable {r phi : Fin n → ℝ} {w : Fin n → ℂ}

theorem tt_antisymm (w : Fin n → ℂ) (j k : Fin n) : tt w k j = - tt w j k := cr_antisymm _ _

theorem Mmix_eq (ε : Fin n → Bool)
    (hP : ∑ k, (if ε k = true then w k else 0) = 0)
    (hN : ∑ k, (if ε k = false then w k else 0) = 0) (p : ℕ) :
    Mmix ε w = 2 * ∑ j, if ε j = true then Dj ε w j p else 0 := by
  classical
  have s1 : Mmix ε w = ∑ j, ∑ k, ((if ε j = true ∧ ε k = false ∧ j < k then tt w j k else 0)
        + (if ε j = true ∧ ε k = false ∧ k < j then - tt w j k else 0)) := by
    unfold Mmix
    have e : ∀ j k : Fin n, (if j < k ∧ ε j ≠ ε k then tt w j k else 0) =
        (if ε j = true ∧ ε k = false ∧ j < k then tt w j k else 0)
        + (if ε j = false ∧ ε k = true ∧ j < k then tt w j k else 0) := by
      intro j k
      rcases hj : ε j <;> rcases hk : ε k <;> simp [hj, hk]
    have e2 : ∑ j, ∑ k, (if ε j = false ∧ ε k = true ∧ j < k then tt w j k else 0)
        = ∑ j, ∑ k, (if ε j = true ∧ ε k = false ∧ k < j then - tt w j k else 0) := by
      rw [sum_comm]
      apply sum_congr rfl; intro j _; apply sum_congr rfl; intro k _
      have hiff : (ε k = false ∧ ε j = true ∧ k < j) ↔ (ε j = true ∧ ε k = false ∧ k < j) := by tauto
      by_cases hc : ε j = true ∧ ε k = false ∧ k < j
      · rw [if_pos hc, if_pos (hiff.2 hc), tt_antisymm]
      · rw [if_neg hc, if_neg (fun h => hc (hiff.1 h))]
    simp_rw [e, sum_add_distrib]
    rw [e2]
  have s2 : ∀ j : Fin n, (∑ k, ((if ε j = true ∧ ε k = false ∧ j < k then tt w j k else 0)
        + (if ε j = true ∧ ε k = false ∧ k < j then - tt w j k else 0)))
        = if ε j = true then -2 * ∑ k, (if ε k = false ∧ (k : ℕ) < (j : ℕ) then tt w j k else 0) else 0 := by
    intro j
    by_cases hj : ε j = true
    · rw [if_pos hj]
      have hpt : ∀ k : Fin n, ((if ε j = true ∧ ε k = false ∧ j < k then tt w j k else 0)
          + (if ε j = true ∧ ε k = false ∧ k < j then - tt w j k else 0))
          = (if ε k = false then tt w j k else 0)
            - 2 * (if ε k = false ∧ (k : ℕ) < (j : ℕ) then tt w j k else 0) := by
        intro k
        by_cases hk : ε k = false
        · have hkj : (k : ℕ) ≠ (j : ℕ) := by
            intro h; have : k = j := Fin.ext h
            rw [this] at hk; simp [hj] at hk
          simp only [hj, hk, true_and, Fin.lt_def]
          split_ifs <;> first | (exfalso; omega) | ring
        · simp [hk]
      simp_rw [hpt]
      rw [sum_sub_distrib, ← mul_sum, sum_cr_right w (fun k => ε k = false) hN j]; ring
    · rw [if_neg hj]; simp [hj]
  have A0 : ∑ j, (if ε j = true then ∑ k, (if ε k = false ∧ (k : ℕ) < p then tt w j k else 0) else 0) = 0 := by
    have : ∀ j, (if ε j = true then ∑ k, (if ε k = false ∧ (k : ℕ) < p then tt w j k else 0) else 0)
        = ∑ k, (if ε k = false ∧ (k : ℕ) < p then (if ε j = true then tt w j k else 0) else 0) := by
      intro j; by_cases h : ε j = true <;> simp [h]
    simp_rw [this]
    rw [sum_comm]
    apply sum_eq_zero; intro k _
    by_cases hk : ε k = false ∧ (k : ℕ) < p
    · simp only [if_pos hk]; exact sum_cr_left w (fun j => ε j = true) hP k
    · simp [hk]
  have hD : ∀ j, (if ε j = true then Dj ε w j p else 0)
      = (if ε j = true then ∑ k, (if ε k = false ∧ (k : ℕ) < p then tt w j k else 0) else 0)
        - (if ε j = true then ∑ k, (if ε k = false ∧ (k : ℕ) < (j : ℕ) then tt w j k else 0) else 0) := by
    intro j; unfold Dj; split_ifs <;> simp
  rw [s1]
  simp_rw [s2, hD]
  rw [sum_sub_distrib, A0]
  have : ∀ j : Fin n, (if ε j = true then -2 * ∑ k, (if ε k = false ∧ (k : ℕ) < (j : ℕ) then tt w j k else 0) else 0)
      = 2 * (0 - (if ε j = true then ∑ k, (if ε k = false ∧ (k : ℕ) < (j : ℕ) then tt w j k else 0) else 0)) := by
    intro j; split_ifs <;> ring
  simp_rw [this]
  rw [← mul_sum]
  simp [sum_sub_distrib]

theorem Mmix_nonneg (hS : Sorted r phi w) (ε : Fin n → Bool)
    (hP : ∑ k, (if ε k = true then w k else 0) = 0)
    (hN : ∑ k, (if ε k = false then w k else 0) = 0) : 0 ≤ Mmix ε w := by
  rw [Mmix_eq ε hP hN 0]
  apply mul_nonneg (by norm_num)
  apply sum_nonneg; intro j _
  by_cases hj : ε j = true
  · rw [if_pos hj]; exact support hS ε hN j hj 0
  · rw [if_neg hj]

theorem Dj_step (ε : Fin n → Bool) (w : Fin n → ℂ) (j m : Fin n) (hm : ε m = false) :
    Dj ε w j ((m : ℕ) + 1) - Dj ε w j (m : ℕ) = tt w j m := by
  have pt : ∀ k : Fin n, (if ε k = false ∧ (k : ℕ) < (m : ℕ) + 1 then tt w j k else 0)
      - (if ε k = false ∧ (k : ℕ) < (m : ℕ) then tt w j k else 0) = if k = m then tt w j k else 0 := by
    intro k
    by_cases hk : k = m
    · subst hk; simp [hm]
    · have hk' : (k : ℕ) ≠ (m : ℕ) := fun h => hk (Fin.ext h)
      by_cases c : ε k = false
      · simp only [c, true_and, hk, if_false]
        split_ifs <;> first | (exfalso; omega) | simp
      · simp [c, hk]
  have hsum : (∑ k, (if ε k = false ∧ (k : ℕ) < (m : ℕ) + 1 then tt w j k else 0))
      - ∑ k, (if ε k = false ∧ (k : ℕ) < (m : ℕ) then tt w j k else 0) = tt w j m := by
    rw [← sum_sub_distrib]; simp_rw [pt]; simp
  unfold Dj; linarith

theorem par_trans (a b m : ℂ) (hm : m.re ≠ 0 ∨ m.im ≠ 0) (h1 : cr a m = 0) (h2 : cr b m = 0) :
    cr a b = 0 := by
  unfold cr at *
  rcases hm with h | h
  · have : m.re * (a.re * b.im - a.im * b.re) = 0 := by linear_combination (-a.re) * h2 + b.re * h1
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' h
    · exact h'
  · have : m.im * (a.re * b.im - a.im * b.re) = 0 := by linear_combination (-a.im) * h2 + b.im * h1
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' h
    · exact h'

theorem mixed_pos (hS : Sorted r phi w) (ε : Fin n → Bool)
    (hP : ∑ k, (if ε k = true then w k else 0) = 0)
    (hN : ∑ k, (if ε k = false then w k else 0) = 0)
    (hexp : ∃ k, ε k = true) (hexn : ∃ k, ε k = false) (hnp : ∃ a b, tt w a b ≠ 0) : 0 < Mmix ε w := by
  rcases (Mmix_nonneg hS ε hP hN).lt_or_eq with h | h
  · exact h
  exfalso
  -- M = 0 : every support term vanishes
  have hz : ∀ j, ε j = true → ∀ m : Fin n, ε m = false → tt w j m = 0 := by
    intro j hj m hm
    have hD : ∀ p, Dj ε w j p = 0 := by
      intro p
      have h0 := Mmix_eq ε hP hN p
      rw [← h] at h0
      have h0' : ∑ i, (if ε i = true then Dj ε w i p else 0) = 0 := by linarith
      have hnn : ∀ i ∈ (univ : Finset (Fin n)), 0 ≤ (if ε i = true then Dj ε w i p else 0) := by
        intro i _
        by_cases hi : ε i = true
        · rw [if_pos hi]; exact support hS ε hN i hi p
        · rw [if_neg hi]
      have := (sum_eq_zero_iff_of_nonneg hnn).1 h0' j (mem_univ _)
      rwa [if_pos hj] at this
    rw [← Dj_step ε w j m hm, hD, hD]; ring
  obtain ⟨m0, hm0⟩ := hexn
  obtain ⟨j0, hj0⟩ := hexp
  have hmne : ∀ m, (w m).re ≠ 0 ∨ (w m).im ≠ 0 := by
    intro m
    by_contra hc
    push_neg at hc
    have h1 := hS.hre m; have h2 := hS.him m
    have hr := hS.hr m
    have e1 : Real.cos (phi m) = 0 := by
      have : r m * Real.cos (phi m) = 0 := by rw [← h1]; exact hc.1
      exact (mul_eq_zero.1 this).resolve_left hr.ne'
    have e2 : Real.sin (phi m) = 0 := by
      have : r m * Real.sin (phi m) = 0 := by rw [← h2]; exact hc.2
      exact (mul_eq_zero.1 this).resolve_left hr.ne'
    have := Real.sin_sq_add_cos_sq (phi m)
    rw [e1, e2] at this; norm_num at this
  obtain ⟨a, b, hab⟩ := hnp
  apply hab
  rcases ha : ε a <;> rcases hb : ε b
  · exact par_trans _ _ _ (hmne j0) (by have h1 := hz j0 hj0 a ha; have h2 := tt_antisymm w j0 a; simp only [tt] at h1 h2; linarith)
      (by have h1 := hz j0 hj0 b hb; have h2 := tt_antisymm w j0 b; simp only [tt] at h1 h2; linarith)
  · have := hz b hb a ha
    rw [tt_antisymm, this]; ring
  · exact hz a ha b hb
  · exact par_trans _ _ _ (hmne m0) (hz a ha m0 hm0) (hz b hb m0 hm0)

end Main

end Erdos634.Draft.LaczFormal.CaseO
