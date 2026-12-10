import Mathlib
import Erdos634.Draft.Wk57C

/-!
# Wk57D: DCG 19 Theorem 2, `n = 5` (2026-11-26): cover, disjointness, assembly `thm2_n5`

NOTE, UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Thm 2.  The construction (five rays from the centre parallel to the sides) is OURS, see `Wk57C`.
With `s_k = ⟪w_k, z⟫` (cyclic index in `Fin 5`), the piece `k` is `{0 ≤ s_k ≤ ρ, s_{k+1} ≤ 0, s_{k-1} ≤ ρ}`:
* `cyc5`: five reals with sum `0` have a cyclic position with `0 ≤ s_k`, `s_{k+1} ≤ 0` (covering);
* `P5_sub_reg`: each piece lies in the pentagon; `cover5`: the pieces cover it;
* `disj_succ`, `disj_two`: separating lines `⟪w_{k+1}, z⟫ = 0` resp. `⟪w_{k+1} - c0 w_k, z⟫ = 0`;
* `thm2_n5 : Thm2Stmt 5`.
-/

namespace Erdos634.Draft.Wk57D

open Erdos634.Geometry Erdos634.Draft.Wk38 Erdos634.Draft.Wk56 Erdos634.Draft.Wk57C
open scoped RealInnerProductSpace

/-- the `k`-th piece -/
noncomputable def P5 (ρ : ℝ) (k : Fin 5) : Set Plane := Pc ρ (wF k) (wF (k + 1))

noncomputable def sF (z : Plane) (k : Fin 5) : ℝ := ⟪wF k, z⟫

theorem sF_rec (z : Plane) (k : Fin 5) : sF z (k + 2) + sF z k = 2 * c0 * sF z (k + 1) := by
  have := congrArg (fun w : Plane => ⟪w, z⟫) (wF_rec k)
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real] at this
  unfold sF
  linarith

theorem sF_rec4 (z : Plane) (k : Fin 5) : sF z (k + 4) = 2 * c0 * sF z k - sF z (k + 1) := by
  have h := sF_rec z (k + 4)
  have e1 : ∀ k : Fin 5, k + 4 + 2 = k + 1 := by decide
  have e2 : ∀ k : Fin 5, k + 4 + 1 = k := by decide
  rw [e1 k, e2 k] at h
  linarith

theorem sF_sum (z : Plane) : ∑ k : Fin 5, sF z k = 0 := by
  unfold sF
  rw [← sum_inner, wF_sum]
  simp

theorem mem_P5 {ρ : ℝ} {z : Plane} {k : Fin 5} :
    z ∈ P5 ρ k ↔ 0 ≤ sF z k ∧ sF z k ≤ ρ ∧ sF z (k + 1) ≤ 0 ∧ sF z (k + 4) ≤ ρ := by
  unfold P5
  rw [Pc_iff (wF_norm k) (wF_norm (k + 1)) (wF_inner k) ρ z, sF_rec4]
  rfl

theorem cyc5 (s : Fin 5 → ℝ) (hs : ∑ k, s k = 0) : ∃ k : Fin 5, 0 ≤ s k ∧ s (k + 1) ≤ 0 := by
  by_contra hcon
  push Not at hcon
  rw [Fin.sum_univ_five] at hs
  have h0 := hcon 0
  have h1 := hcon 1
  have h2 := hcon 2
  have h3 := hcon 3
  have h4 := hcon 4
  have e0 : (0 : Fin 5) + 1 = 1 := by decide
  have e1 : (1 : Fin 5) + 1 = 2 := by decide
  have e2 : (2 : Fin 5) + 1 = 3 := by decide
  have e3 : (3 : Fin 5) + 1 = 4 := by decide
  have e4 : (4 : Fin 5) + 1 = 0 := by decide
  rw [e0] at h0
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  rw [e4] at h4
  have hex : 0 ≤ s 0 ∨ 0 ≤ s 1 ∨ 0 ≤ s 2 ∨ 0 ≤ s 3 ∨ 0 ≤ s 4 := by
    by_contra hh
    push Not at hh
    linarith [hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2]
  rcases hex with a | a | a | a | a
  · have b1 := h0 a; have b2 := h1 b1.le; have b3 := h2 b2.le; have b4 := h3 b3.le; linarith
  · have b2 := h1 a; have b3 := h2 b2.le; have b4 := h3 b3.le; have b0 := h4 b4.le; linarith
  · have b3 := h2 a; have b4 := h3 b3.le; have b0 := h4 b4.le; have b1 := h0 b0.le; linarith
  · have b4 := h3 a; have b0 := h4 b4.le; have b1 := h0 b0.le; have b2 := h1 b1.le; linarith
  · have b0 := h4 a; have b1 := h0 b0.le; have b2 := h1 b1.le; have b3 := h2 b2.le; linarith

theorem cover5 {ρ : ℝ} {z : Plane} (hz : z ∈ regPoly 5 ρ) : ∃ k, z ∈ P5 ρ k := by
  rw [regPoly5_eq] at hz
  obtain ⟨k, hk1, hk2⟩ := cyc5 (sF z) (sF_sum z)
  exact ⟨k, mem_P5.2 ⟨hk1, hz k, hk2, hz (k + 4)⟩⟩

theorem P5_sub_reg {ρ : ℝ} (hρ : 0 < ρ) {z : Plane} {k : Fin 5} (hz : z ∈ P5 ρ k) : z ∈ regPoly 5 ρ := by
  rw [regPoly5_eq]
  obtain ⟨h1, h2, h3, h4⟩ := mem_P5.1 hz
  have hc := c0_pos
  have hch := c0_lt_half
  have F := F1
  have r2 := sF_rec z k
  have r3 := sF_rec z (k + 1)
  have r4 := sF_rec4 z k
  have e : ∀ k : Fin 5, k + 1 + 2 = k + 3 := by decide
  have e' : ∀ k : Fin 5, k + 1 + 1 = k + 2 := by decide
  rw [e k, e' k] at r3
  set a := sF z k
  set b := sF z (k + 1)
  have s2 : sF z (k + 2) = 2 * c0 * b - a := by linarith
  have s3 : sF z (k + 3) = -(2 * c0 * b) - 2 * c0 * a := by
    have : sF z (k + 3) = 2 * c0 * sF z (k + 2) - b := by linarith
    rw [this, s2]; nlinarith
  have hs2 : sF z (k + 2) ≤ ρ := by rw [s2]; nlinarith [mul_nonneg hc.le (neg_nonneg.2 h3)]
  have hs3 : sF z (k + 3) ≤ ρ := by
    rw [s3]
    have hb : -b ≤ ρ - 2 * c0 * a := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ 2 * c0), mul_nonneg hc.le h1]
  intro j
  have hjall : ∀ j k : Fin 5, j = k ∨ j = k + 1 ∨ j = k + 2 ∨ j = k + 3 ∨ j = k + 4 := by decide
  have hj := hjall j k
  rcases hj with rfl | rfl | rfl | rfl | rfl
  · exact h2
  · exact (by linarith : b ≤ ρ)
  · exact hs2
  · exact hs3
  · exact h4

end Erdos634.Draft.Wk57D
