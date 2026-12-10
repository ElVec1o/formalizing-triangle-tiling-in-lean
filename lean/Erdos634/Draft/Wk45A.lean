import Mathlib
import Erdos634.Draft.Wk44F
import Erdos634.Draft.Wk42B

/-!
# Wk45A: a strictly convex polygon `ConvPoly M` is a `SimpleLoop M` with `0 < shoe` and proper corners (2026-11-26)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorem 14 and Lemma 12: a convex polygon is a polygon), Beeson-Zhang (corpus machinery).

* `convLoop P : SimpleLoop M` with the same vertices (adjacent edges meet exactly in their common vertex; non-adjacent edges are disjoint, because every other vertex is strictly left of an edge).
* `shoe_fan`: `shoe f = sum_i oriP (f 0) (f i) (f (i+1))` (pure algebra from the antisymmetry of the cochain `cc`).
* `shoe_pos`: `0 < shoe P.v`.   `hcorner_conv`: every vertex is a genuine corner (`oriP (v (i-1)) (v i) (v (i+1)) != 0`).
-/

namespace Erdos634.Draft.Wk45A

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E
open Erdos634.Draft.Wk25Shoe (shoe cc cc_anti oriP_cc)

section
variable {M : ℕ} [NeZero M] (P : ConvPoly M)

theorem left_oriP {i j : Fin M} (h1 : j ≠ i) (h2 : j ≠ i + 1) : 0 < oriP (P.v i) (P.v (i + 1)) (P.v j) := by
  have := P.left i j h1 h2
  simp only [cross2, PiLp.sub_apply] at this
  unfold oriP
  linarith

theorem oriP_comb (u w p q : Plane) (a b : ℝ) (hab : a + b = 1) :
    oriP u w (a • p + b • q) = a * oriP u w p + b * oriP u w q := by
  simp only [oriP, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination (((w 0 - u 0) * u 1 - (w 1 - u 1) * u 0)) * hab

theorem seg_pos (u w p q x : Plane) (hp : 0 < oriP u w p) (hq : 0 < oriP u w q) (hx : x ∈ segment ℝ p q) :
    0 < oriP u w x := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
  rw [oriP_comb u w p q a b hab]
  rcases ha.lt_or_eq with ha' | ha'
  · have := mul_pos ha' hp
    have := mul_nonneg hb hq.le
    linarith
  · have hb' : b = 1 := by linarith
    subst hb'
    rw [← ha']
    simpa using hq

/-- A strictly convex polygon is a simple loop with the same vertices. -/
noncomputable def convLoop : SimpleLoop M where
  v := P.v
  three_le := P.three_le
  nonadj := by
    intro i j hji hji1 hj1i
    rw [Set.disjoint_left]
    intro x hx hx'
    have h0 : oriP (P.v i) (P.v (i + 1)) x = 0 := oriP_seg_zero _ _ _ hx
    have hj : 0 < oriP (P.v i) (P.v (i + 1)) (P.v j) := left_oriP P hji hji1
    have hj' : 0 < oriP (P.v i) (P.v (i + 1)) (P.v (j + 1)) :=
      left_oriP P (fun h => hj1i h) (fun h => hji (add_right_cancel h))
    have := seg_pos _ _ _ _ x hj hj' hx'
    linarith
  adj := by
    intro i
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := ConvPoly.fin_facts P.three_le i
    have hc : 0 < oriP (P.v i) (P.v (i + 1)) (P.v (i + 2)) := left_oriP P f2 f3
    apply Set.eq_singleton_iff_unique_mem.mpr
    refine ⟨⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩, ?_⟩
    rintro x ⟨hx1, hx2⟩
    have h0 : oriP (P.v i) (P.v (i + 1)) x = 0 := oriP_seg_zero _ _ _ hx1
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx2
    rw [oriP_comb _ _ _ _ a b hab, oriP_self_right] at h0
    have hb0 : b = 0 := by
      have : b * oriP (P.v i) (P.v (i + 1)) (P.v (i + 2)) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h hc.ne'
    have ha1 : a = 1 := by linarith
    rw [hb0, ha1]; simp

theorem convLoop_v : (convLoop P).v = P.v := rfl

end

theorem shoe_fan {n : ℕ} [NeZero n] (f : Fin n → Plane) : shoe f = ∑ i, oriP (f 0) (f i) (f (i + 1)) := by
  have h1 : ∑ i : Fin n, cc (f (i + 1)) (f 0) = ∑ i : Fin n, cc (f i) (f 0) :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun i => rfl)
  have h2 : ∑ i : Fin n, cc (f i) (f 0) = - ∑ i : Fin n, cc (f 0) (f i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => cc_anti _ _)
  simp only [oriP_cc, Finset.sum_add_distrib]
  rw [h1, h2]
  unfold shoe
  ring

section
variable {M : ℕ} [NeZero M] (P : ConvPoly M)

theorem fan_term_nonneg (i : Fin M) : 0 ≤ oriP (P.v 0) (P.v i) (P.v (i + 1)) := by
  by_cases hi : i = 0
  · subst hi; simp [oriP]
  by_cases hi1 : i + 1 = 0
  · rw [hi1]; rw [oriP_self_left]
  · have h := left_oriP P (i := i) (j := 0) (Ne.symm hi) (Ne.symm hi1)
    have e : oriP (P.v 0) (P.v i) (P.v (i + 1)) = oriP (P.v i) (P.v (i + 1)) (P.v 0) := by unfold oriP; ring
    rw [e]; exact h.le

theorem shoe_pos : 0 < shoe P.v := by
  rw [shoe_fan]
  have hM := P.three_le
  have h1 : (1 : Fin M) ≠ 0 := fin_one_ne_zero' (by omega)
  have h2 : (2 : Fin M) ≠ 0 := fin_two_ne_zero' hM
  have hpos : 0 < oriP (P.v 0) (P.v 1) (P.v (1 + 1)) := by
    have h := left_oriP P (i := 1) (j := 0) (Ne.symm h1) (by rw [fin_one_add_one]; exact Ne.symm h2)
    have e : oriP (P.v 0) (P.v 1) (P.v (1 + 1)) = oriP (P.v 1) (P.v (1 + 1)) (P.v 0) := by unfold oriP; ring
    rw [e]; exact h
  exact Finset.sum_pos' (fun i _ => fan_term_nonneg P i) ⟨1, Finset.mem_univ _, hpos⟩

theorem hcorner_conv (i : Fin M) : oriP (P.v (i - 1)) (P.v i) (P.v (i + 1)) ≠ 0 := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := ConvPoly.fin_facts P.three_le i
  have h := left_oriP P (i := i - 1) (j := i + 1) f4 (by rw [f5]; exact f1)
  rw [f5] at h
  exact h.ne'

end

end Erdos634.Draft.Wk45A

#print axioms Erdos634.Draft.Wk45A.convLoop
#print axioms Erdos634.Draft.Wk45A.shoe_pos
#print axioms Erdos634.Draft.Wk45A.hcorner_conv
