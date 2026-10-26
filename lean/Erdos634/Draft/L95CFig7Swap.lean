import Erdos634.Draft.LaczFormalL35Print

/-!
# L95C Fig7Swap: the `alpha <-> beta` symmetry behind the repair of Fig. 7 (Stage B2, 2026-10-26)

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) 79-94, Thm 2.5, Fig. 7), Beeson, Beeson-Zhang, Zhang, Roșu, Paliy, Herdt.
Formalization debt, not progress on the /goal outcomes.

`L95CFig7Fail` shows that the second and the fifth picture of Fig. 7 (targets `(2 alpha, 2 beta, alpha + beta)` and `(alpha + beta)^3`) close
iff `b <= a` (`a, b` the sides of the tile opposite `alpha, beta`).  Here:

* `H_swap`, `H_swap_iff`: the hypotheses of Thm 2.5 (`sqrt 3 sin alpha` and `cos alpha` rational) hold for `alpha` iff they hold for
  `beta = pi/3 - alpha` (`cos beta = (cos alpha + sqrt 3 sin alpha)/2`, `sqrt 3 sin beta = (3 cos alpha - sqrt 3 sin alpha)/2`).
* `swap_targets`, `concl_swap`: the targets `(2 alpha, 2 beta, alpha + beta)` and `(alpha + beta)^3` and the printed conclusion are symmetric under
  `alpha <-> beta` (relabelling of the vertices of the target resp. of the model).
* `sin_cmp_iff`, `ratio_cube_iff`: `sin beta <= sin alpha` iff `alpha >= pi/6` iff `(sin beta / sin alpha)^3 <= 1` (the sides are
  proportional to the sines: law of sines), which is the closing criterion of `L95CFig7Fail`.
* `fig7_swap_reduction`: the printed statement for these two targets, for all admissible `alpha`, follows from the same statement for `alpha >= pi/6` (the
  range in which the pictures close).  The repair is therefore a symmetry, not a new construction; it is printed nowhere in the paper
  (the existing Lean, `LaczL34`/`LaczL33`, says "for a < b exchange alpha and beta").  `ordered_case_holds` shows the hypothesis is satisfied (it is a
  consequence of `LaczL35.thm25_printed`), so nothing is vacuous.
-/

namespace Erdos634.L95C.Swap

open Erdos634 Erdos634.LaczL35 Erdos634.Geometry

/-- The hypotheses of Laczkovich's Theorem 2.5 on `alpha`: `sqrt 3 sin alpha` and `cos alpha` rational. -/
def H (α : ℝ) : Prop := (∃ u : ℚ, Real.sqrt 3 * Real.sin α = u) ∧ (∃ v : ℚ, Real.cos α = v)

theorem H_swap (α : ℝ) (h : H α) : H (Real.pi / 3 - α) := by
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := h
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  refine ⟨⟨(3 * v - u) / 2, ?_⟩, ⟨(v + u) / 2, ?_⟩⟩
  · rw [Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_three]
    push_cast
    rw [← hu, ← hv]
    linear_combination (Real.cos α / 2) * h3
  · rw [Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast
    rw [← hv]
    have : Real.sqrt 3 / 2 * Real.sin α = (Real.sqrt 3 * Real.sin α) / 2 := by ring
    rw [this, hu]; ring

theorem H_swap_iff (α : ℝ) : H α ↔ H (Real.pi / 3 - α) := by
  refine ⟨H_swap α, fun h => ?_⟩
  have := H_swap _ h
  rwa [show Real.pi / 3 - (Real.pi / 3 - α) = α by ring] at this

theorem swap_range (α : ℝ) (h0 : 0 < α) (h1 : α < Real.pi / 3) :
    0 < Real.pi / 3 - α ∧ Real.pi / 3 - α < Real.pi / 3 ∧ (Real.pi / 6 ≤ α ∨ Real.pi / 6 ≤ Real.pi / 3 - α) := by
  have := Real.pi_pos
  refine ⟨by linarith, by linarith, ?_⟩
  by_cases h : Real.pi / 6 ≤ α
  · exact Or.inl h
  · right; linarith

theorem hasAngles_congr {T : Tri} {x y z x' y' z' : ℝ} (h : HasAngles T x y z) (hx : x = x') (hy : y = y') (hz : z = z') :
    HasAngles T x' y' z' := by subst hx hy hz; exact h

/-- The two targets, written with `(alpha', beta') = (beta, alpha)`, are the same angle triples up to the order. -/
theorem swap_targets (T : Tri) (α : ℝ) :
    (HasAngles T (2 * α) (2 * (Real.pi / 3 - α)) (α + (Real.pi / 3 - α)) ∨
      HasAngles T (α + (Real.pi / 3 - α)) (α + (Real.pi / 3 - α)) (α + (Real.pi / 3 - α))) →
    (HasAngles T (2 * (Real.pi / 3 - α)) (2 * (Real.pi / 3 - (Real.pi / 3 - α)))
        ((Real.pi / 3 - α) + (Real.pi / 3 - (Real.pi / 3 - α))) ∨
      HasAngles T ((Real.pi / 3 - α) + (Real.pi / 3 - (Real.pi / 3 - α))) ((Real.pi / 3 - α) + (Real.pi / 3 - (Real.pi / 3 - α)))
        ((Real.pi / 3 - α) + (Real.pi / 3 - (Real.pi / 3 - α)))) := by
  have e : Real.pi / 3 - (Real.pi / 3 - α) = α := by ring
  rintro (h | h)
  · left; exact hasAngles_congr h.s01 rfl (by rw [e]) (by rw [e]; ring)
  · right; rw [e]; rw [show (Real.pi / 3 - α + α) = α + (Real.pi / 3 - α) by ring]; exact h

/-- The printed conclusion is symmetric in `(alpha, beta)`: relabel the two first vertices of the model. -/
theorem concl_swap {T : Tri} {α β γ : ℝ} (h : PrintedConcl T α β γ) : PrintedConcl T β α γ := by
  obtain ⟨Δ', h0, h1, h2, M, D, hD, hC⟩ := h
  refine ⟨permT Δ' (Equiv.swap 0 1), ?_, ?_, ?_, M, D, hD, ?_⟩
  · rw [vang_permT, show Equiv.swap (0 : Fin 3) 1 0 = 1 by decide]; exact h1
  · rw [vang_permT, show Equiv.swap (0 : Fin 3) 1 1 = 0 by decide]; exact h0
  · rw [vang_permT, show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide]; exact h2
  · exact hC.trans (Erdos634.SssCongruent.congruent_permTri Δ' (Equiv.swap 0 1)).symm

/-- `sin beta <= sin alpha` iff `alpha >= pi/6` (for `alpha + beta = pi/3`, `0 < alpha < pi/3`): `a >= b` for the sides of the tile. -/
theorem sin_cmp_iff (α : ℝ) (h0 : 0 < α) (h1 : α < Real.pi / 3) :
    Real.sin (Real.pi / 3 - α) ≤ Real.sin α ↔ Real.pi / 6 ≤ α := by
  have hp := Real.pi_pos
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := α) (y := Real.pi / 3 - α) (by linarith) (by linarith) (by linarith)
    linarith
  · intro h
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

/-- `(sin beta / sin alpha)^3 <= 1` iff `alpha >= pi/6` (the closing condition of the fifth picture, `|ZM| / |ZBL| = (b/a)^3`). -/
theorem ratio_cube_iff (α : ℝ) (h0 : 0 < α) (h1 : α < Real.pi / 3) :
    (Real.sin (Real.pi / 3 - α) / Real.sin α) ^ 3 ≤ 1 ↔ Real.pi / 6 ≤ α := by
  have hp := Real.pi_pos
  have hs : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hs' : 0 ≤ Real.sin (Real.pi / 3 - α) := (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
  rw [← sin_cmp_iff α h0 h1, pow_le_one_iff_of_nonneg (by positivity) (by norm_num), div_le_one hs]

/-- **Reduction.**  The printed statement of Thm 2.5 for the targets `(2 alpha, 2 beta, alpha + beta)` and `(alpha + beta)^3` holds for ALL admissible `alpha`
as soon as it holds for `alpha >= pi/6`, the range in which the second and fifth pictures of Fig. 7 close. -/
theorem fig7_swap_reduction
    (Hord : ∀ α : ℝ, 0 < α → α < Real.pi / 3 → Real.pi / 6 ≤ α → H α → ∀ T : Tri,
      (HasAngles T (2 * α) (2 * (Real.pi / 3 - α)) (α + (Real.pi / 3 - α)) ∨
        HasAngles T (α + (Real.pi / 3 - α)) (α + (Real.pi / 3 - α)) (α + (Real.pi / 3 - α))) →
      PrintedConcl T α (Real.pi / 3 - α) (2 * Real.pi / 3)) :
    ∀ α : ℝ, 0 < α → α < Real.pi / 3 → H α → ∀ T : Tri,
      (HasAngles T (2 * α) (2 * (Real.pi / 3 - α)) (α + (Real.pi / 3 - α)) ∨
        HasAngles T (α + (Real.pi / 3 - α)) (α + (Real.pi / 3 - α)) (α + (Real.pi / 3 - α))) →
      PrintedConcl T α (Real.pi / 3 - α) (2 * Real.pi / 3) := by
  intro α h0 h1 hH T hT
  obtain ⟨g0, g1, g2⟩ := swap_range α h0 h1
  by_cases hα : Real.pi / 6 ≤ α
  · exact Hord α h0 h1 hα hH T hT
  · have hβ : Real.pi / 6 ≤ Real.pi / 3 - α := by rcases g2 with h | h; exact absurd h hα; exact h
    have := Hord (Real.pi / 3 - α) g0 g1 hβ (H_swap α hH) T (swap_targets T α hT)
    rw [show Real.pi / 3 - (Real.pi / 3 - α) = α by ring] at this
    exact concl_swap this

/-- Non-vacuity: the hypothesis of `fig7_swap_reduction` is TRUE (it follows from `LaczL35.thm25_printed`), so the reduction is a statement between two
true propositions, and the Lean theorem `thm25_printed` itself already contains the full-range statement. -/
theorem ordered_case_holds : ∀ α : ℝ, 0 < α → α < Real.pi / 3 → Real.pi / 6 ≤ α → H α → ∀ T : Tri,
      (HasAngles T (2 * α) (2 * (Real.pi / 3 - α)) (α + (Real.pi / 3 - α)) ∨
        HasAngles T (α + (Real.pi / 3 - α)) (α + (Real.pi / 3 - α)) (α + (Real.pi / 3 - α))) →
      PrintedConcl T α (Real.pi / 3 - α) (2 * Real.pi / 3) := by
  intro α h0 h1 _ hH T hT
  refine thm25_printed α (Real.pi / 3 - α) (2 * Real.pi / 3) h0 h1 hH.1 hH.2 rfl rfl T ?_
  rcases hT with h | h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

end Erdos634.L95C.Swap

#print axioms Erdos634.L95C.Swap.H_swap_iff
#print axioms Erdos634.L95C.Swap.concl_swap
#print axioms Erdos634.L95C.Swap.sin_cmp_iff
#print axioms Erdos634.L95C.Swap.ratio_cube_iff
#print axioms Erdos634.L95C.Swap.fig7_swap_reduction
#print axioms Erdos634.L95C.Swap.ordered_case_holds
