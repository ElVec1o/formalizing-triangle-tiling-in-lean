import Mathlib
import Erdos634.Draft.Wk57D

/-!
# Wk57E: DCG 19 Theorem 2, `n = 5`: disjointness and the theorem `thm2_n5` (2026-11-26)

NOTE, UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Thm 2.  The five-piece construction is OURS (the print's `n = 5` text was not consulted).
* `disj_succ`: `P_k, P_{k+1}` are separated by `⟪w_{k+1}, z⟫ = 0`; `disj_two`: `P_k, P_{k+2}` by `⟪w_{k+1} - c0 w_k, z⟫ = 0`; `disj_all`: every pair.
* `thm2_n5 : Thm2Stmt 5`: for every `ρ > 0` the regular pentagon of apothem `ρ` is the union of five pairwise similar (indeed congruent) symmetric trapezoids,
  disjoint interiors, model `(c, b, h) = (c0/s0, 1/s0, 1) = (cot 72°, 1/sin 72°, 1)`.
* Witness / controls: `P5_nonempty` (every piece is nonempty), `P5_ne_reg` (a piece is a proper part of the pentagon).
-/

namespace Erdos634.Draft.Wk57E

open Erdos634.Geometry Erdos634.Draft.Wk38 Erdos634.Draft.Wk56 Erdos634.Draft.Wk57C Erdos634.Draft.Wk57D
open scoped RealInnerProductSpace

theorem wF_ne_zero (k : Fin 5) : wF k ≠ 0 := by
  intro h
  have := wF_norm k
  rw [h, norm_zero] at this
  norm_num at this

theorem disj_succ (ρ : ℝ) (i : Fin 5) : Disjoint (interior (P5 ρ i)) (interior (P5 ρ (i + 1))) := by
  refine disjoint_interior_of_halfplanes (m := wF (i + 1)) (wF_ne_zero _) (r := 0) ?_ ?_
  · intro z hz
    exact (mem_P5.1 hz).2.2.1
  · intro z hz
    exact (mem_P5.1 hz).1

theorem disj_two (ρ : ℝ) (i : Fin 5) : Disjoint (interior (P5 ρ i)) (interior (P5 ρ (i + 2))) := by
  have hc := c0_pos
  have hch := c0_lt_half
  have F := F1
  have hm : wF (i + 1) - c0 • wF i ≠ 0 := by
    intro h
    have h' : wF (i + 1) = c0 • wF i := sub_eq_zero.1 h
    have := congrArg norm h'
    rw [wF_norm, norm_smul, wF_norm, Real.norm_eq_abs, abs_of_pos hc] at this
    linarith
  have hin : ∀ z : Plane, ⟪wF (i + 1) - c0 • wF i, z⟫ = sF z (i + 1) - c0 * sF z i := by
    intro z
    simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    rfl
  refine disjoint_interior_of_halfplanes (m := wF (i + 1) - c0 • wF i) hm (r := 0) ?_ ?_
  · intro z hz
    obtain ⟨h1, h2, h3, h4⟩ := mem_P5.1 hz
    show ⟪wF (i + 1) - c0 • wF i, z⟫ ≤ 0
    rw [hin]
    nlinarith [mul_nonneg hc.le h1]
  · intro z hz
    obtain ⟨h1, h2, h3, h4⟩ := mem_P5.1 hz
    show 0 ≤ ⟪wF (i + 1) - c0 • wF i, z⟫
    rw [hin]
    have e : ∀ k : Fin 5, k + 2 + 1 = k + 3 := by decide
    have e1 : ∀ k : Fin 5, k + 1 + 2 = k + 3 := by decide
    have e2 : ∀ k : Fin 5, k + 1 + 1 = k + 2 := by decide
    rw [e i] at h3
    have r2 := sF_rec z i
    have r3 := sF_rec z (i + 1)
    rw [e1 i, e2 i] at r3
    have key : 4 * c0 * (sF z (i + 1) - c0 * sF z i) = sF z (i + 2) - sF z (i + 3) := by
      have s3 : sF z (i + 3) = 2 * c0 * sF z (i + 2) - sF z (i + 1) := by linarith
      have s2 : sF z (i + 2) = 2 * c0 * sF z (i + 1) - sF z i := by linarith
      rw [s3, s2]
      linear_combination (sF z (i + 1) - sF z i) * F
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_pos_of_neg (by linarith : 0 < 4 * c0) hneg
    linarith

theorem disj_all (ρ : ℝ) (i j : Fin 5) (h : i ≠ j) : Disjoint (interior (P5 ρ i)) (interior (P5 ρ j)) := by
  have hall : ∀ i j : Fin 5, i ≠ j → j = i + 1 ∨ j = i + 2 ∨ i = j + 2 ∨ i = j + 1 := by decide
  rcases hall i j h with rfl | rfl | rfl | rfl
  · exact disj_succ ρ i
  · exact disj_two ρ i
  · exact (disj_two ρ j).symm
  · exact (disj_succ ρ j).symm

/-- **DCG 19 (1998), Theorem 2, geometric half, `n = 5`.** -/
theorem thm2_n5 : Thm2Stmt 5 := by
  intro ρ hρ
  have hc := c0_pos
  have hch := c0_lt_half
  have hs := s0_pos
  refine SimTrapDec_of_fin (P := P5 ρ) (c := c0 / s0) (b := 1 / s0) (h := 1) one_pos (by positivity) ?_ ?_ ?_ ?_
  · have : 1 / s0 - 2 * 1 * (c0 / s0) = (1 - 2 * c0) / s0 := by field_simp
    rw [this]
    exact div_pos (by linarith) hs
  · intro k
    exact Pc_simtrap (wF_norm k) (wF_norm (k + 1)) (wF_inner k) hρ
  · ext z
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨k, hk⟩
      exact P5_sub_reg hρ hk
    · intro hz
      exact cover5 hz
  · intro i j hij
    exact disj_all ρ i j hij

/-! ### Witness and negative controls -/

/-- every piece is nonempty (the decomposition is not vacuous) -/
theorem P5_nonempty (ρ : ℝ) (hρ : 0 < ρ) (k : Fin 5) : (P5 ρ k).Nonempty :=
  SimTrap_nonempty one_pos (by have := s0_pos; positivity)
    (Pc_simtrap (wF_norm k) (wF_norm (k + 1)) (wF_inner k) hρ)

/-- a piece is a PROPER part of the pentagon: the point `(-ρ, 0)` is in the pentagon but not in piece `0` -/
theorem P5_ne_reg (ρ : ℝ) (hρ : 0 < ρ) : P5 ρ 0 ≠ regPoly 5 ρ := by
  have hc := c0_pos
  have hch := c0_lt_half
  intro h
  have hz : (pt (-ρ) 0 : Plane) ∈ regPoly 5 ρ := by
    rw [regPoly5_eq]
    intro k
    fin_cases k
    · show ⟪pt 1 0, pt (-ρ) 0⟫ ≤ ρ
      rw [inner_eq]; simp; linarith
    · show ⟪pt c0 s0, pt (-ρ) 0⟫ ≤ ρ
      rw [inner_eq]; simp only [pt_zero, pt_one]; nlinarith
    · show ⟪pt (-c0 - 1 / 2) (2 * s0 * c0), pt (-ρ) 0⟫ ≤ ρ
      rw [inner_eq]; simp only [pt_zero, pt_one]; nlinarith
    · show ⟪pt (-c0 - 1 / 2) (-(2 * s0 * c0)), pt (-ρ) 0⟫ ≤ ρ
      rw [inner_eq]; simp only [pt_zero, pt_one]; nlinarith
    · show ⟪pt c0 (-s0), pt (-ρ) 0⟫ ≤ ρ
      rw [inner_eq]; simp only [pt_zero, pt_one]; nlinarith
  rw [← h] at hz
  have := (mem_P5.1 hz).1
  have e : sF (pt (-ρ) 0) 0 = -ρ := by
    unfold sF
    show ⟪pt 1 0, pt (-ρ) 0⟫ = -ρ
    rw [inner_eq]; simp
  rw [e] at this
  linarith

end Erdos634.Draft.Wk57E

#print axioms Erdos634.Draft.Wk57E.thm2_n5
#print axioms Erdos634.Draft.Wk57E.P5_nonempty
#print axioms Erdos634.Draft.Wk57E.P5_ne_reg
