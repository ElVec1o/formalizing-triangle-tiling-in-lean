import Mathlib
import Erdos634.Draft.BeesonZ22

/-!
# Beeson-Zhang (arXiv 2604.01314v1), Table 2: the arithmetic of the vertex types

NOTE, UNAUDITED.  Credit: Beeson-Zhang (arXiv 2604.01314v1, Sect. 2.2, Table 2), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

Printed (Sect. 2.2, "Types of Vertices", Table 2 "Vertex types", columns Name | (alpha,beta,gamma) | Angle sum):
`simple (1,1,1) pi; star (3,3,0) pi; center (0,0,3) 2pi; double star (6,6,0) 2pi; gamma-star (4,4,1) 2pi; double simple (2,2,2) 2pi`.
Printed argument: "Since R has noncommensurable angles, we must have an equal number of alpha's and beta's at a pi- or 2pi-vertex X, so the
number of gamma's determine the other angles: pi-vertex: if there is a gamma angle at X then the other two are an alpha and a beta, and X is a
simple vertex. If there is no gamma angle, then since pi = 3 alpha + 3 beta, X is a star. 2pi-vertex: three gammas center; two gammas double
simple (2,2,2); one gamma, gamma-star (4,4,1); none, double star (6,6,0)."  (gamma = 2 pi / 3, so alpha + beta = pi / 3.)

Here: the pure real arithmetic.  `classify`: if `a alpha + b beta + c gamma = q pi` (`q in {1,2}`), `alpha + beta + gamma = pi`, `gamma = 2 pi / 3`
and `alpha` is not a rational multiple of `pi`, then `a = b` and `(a,c)` is one of the six rows of Table 2.  `exists_vt` packages the
conclusion as a `BeesonZ22.VT`.  NOT here: the geometric reading of `a, b, c, q` at a vertex of a tiling (file `BeesonZ61B`).
Printed gap: none (the printed argument is correct; it tacitly takes `alpha` irrational, which is the hypothesis `hirr`).
-/

namespace Erdos634.Draft.BeesonZ61

open Erdos634.Draft.BeesonZ22

theorem classify (α β γ : ℝ) (hsum : α + β + γ = Real.pi) (hγ : γ = 2 * Real.pi / 3)
    (hirr : ∀ r : ℚ, α ≠ (r : ℝ) * Real.pi) (a b c q : ℕ) (hq : q = 1 ∨ q = 2)
    (h : (a : ℝ) * α + b * β + c * γ = q * Real.pi) :
    a = b ∧ ((q = 1 ∧ ((a = 3 ∧ c = 0) ∨ (a = 1 ∧ c = 1))) ∨
      (q = 2 ∧ ((a = 6 ∧ c = 0) ∨ (a = 4 ∧ c = 1) ∨ (a = 2 ∧ c = 2) ∨ (a = 0 ∧ c = 3)))) := by
  have hβ : β = Real.pi / 3 - α := by linarith
  have hpi := Real.pi_pos
  have hab : a = b := by
    by_contra hne
    have hne' : (a : ℝ) - b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
    apply hirr (((q : ℚ) - b / 3 - 2 * c / 3) / ((a : ℚ) - b))
    push_cast
    rw [div_mul_eq_mul_div, eq_div_iff hne']
    rw [hβ, hγ] at h
    linarith
  subst hab
  have h2 : ((a : ℝ) + 2 * c) * Real.pi = (3 * q) * Real.pi := by
    rw [hβ, hγ] at h
    linarith
  have h3 : (a : ℝ) + 2 * c = 3 * q := mul_right_cancel₀ hpi.ne' h2
  have h4 : a + 2 * c = 3 * q := by exact_mod_cast h3
  refine ⟨rfl, ?_⟩
  omega

theorem exists_vt (α β γ : ℝ) (hsum : α + β + γ = Real.pi) (hγ : γ = 2 * Real.pi / 3)
    (hirr : ∀ r : ℚ, α ≠ (r : ℝ) * Real.pi) (a b c q : ℕ) (hq : q = 1 ∨ q = 2)
    (h : (a : ℝ) * α + b * β + c * γ = q * Real.pi) :
    ∃ t : VT, a = t.a ∧ b = t.b ∧ c = t.g := by
  obtain ⟨hab, h'⟩ := classify α β γ hsum hγ hirr a b c q hq h
  subst hab
  rcases h' with ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨.star, rfl, rfl, rfl⟩
  · exact ⟨.simple, rfl, rfl, rfl⟩
  · exact ⟨.dstar, rfl, rfl, rfl⟩
  · exact ⟨.gstar, rfl, rfl, rfl⟩
  · exact ⟨.dsimple, rfl, rfl, rfl⟩
  · exact ⟨.center, rfl, rfl, rfl⟩

/-- The `q = 1` rows are exactly `simple` and `star`. -/
theorem pi_vertex_types (α β γ : ℝ) (hsum : α + β + γ = Real.pi) (hγ : γ = 2 * Real.pi / 3)
    (hirr : ∀ r : ℚ, α ≠ (r : ℝ) * Real.pi) (a b c : ℕ)
    (h : (a : ℝ) * α + b * β + c * γ = Real.pi) :
    ∃ t : VT, (t = .simple ∨ t = .star) ∧ a = t.a ∧ b = t.b ∧ c = t.g := by
  have h1 : (a : ℝ) * α + b * β + c * γ = ((1 : ℕ) : ℝ) * Real.pi := by simpa using h
  obtain ⟨hab, h'⟩ := classify α β γ hsum hγ hirr a b c 1 (Or.inl rfl) h1
  subst hab
  rcases h' with ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨h2, -⟩
  · exact ⟨.star, Or.inr rfl, rfl, rfl, rfl⟩
  · exact ⟨.simple, Or.inl rfl, rfl, rfl, rfl⟩
  · omega

#print axioms classify
#print axioms exists_vt

end Erdos634.Draft.BeesonZ61
