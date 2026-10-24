import Mathlib
import Erdos634.Draft.L32FanNA

/-!
# DCG 48 (2012) Remark 2.3, general N, part B: the polygon `ConvPoly (m+2)` and its half-plane description

NOTE, UNAUDITED.  Credit: Laczkovich (DCG 48 (2012), Remark 2.3), Beeson-Zhang.  Formalization debt.
-/

namespace Erdos634.Draft.L32FanN

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.LaczFormal.Thm21

variable (m : ℕ) (γ : ℝ)

theorem val_succ (i : Fin (m + 2)) :
    ((i + 1 : Fin (m + 2)) : ℕ) = if (i : ℕ) = m + 1 then 0 else (i : ℕ) + 1 := by
  rw [Fin.val_add_one]
  by_cases h : (i : ℕ) = m + 1
  · rw [if_pos h, if_pos (Fin.ext (by simpa using h))]
  · rw [if_neg h, if_neg (fun e => h (by simpa using congrArg Fin.val e))]

/-- The vertices `X, P_0, ..., P_m` as a `Fin (m+2)`-indexed family. -/
noncomputable def fanV : Fin (m + 2) → Plane := fun i => vtx γ i

theorem fan_left (hg : 0 < γ) (hmg : (m : ℝ) * γ < Real.pi) :
    ∀ i j : Fin (m + 2), j ≠ i → j ≠ i + 1 → 0 < cross2 (fanV m γ (i + 1) - fanV m γ i) (fanV m γ j - fanV m γ i) := by
  intro i j h1 h2
  have e1 : (j : ℕ) ≠ i := fun h => h1 (Fin.ext h)
  have e2 : (j : ℕ) ≠ (if (i : ℕ) = m + 1 then 0 else (i : ℕ) + 1) := fun h => h2 (Fin.ext (by rw [val_succ]; exact h))
  have := left_nat m γ hg hmg i j (by omega) (by omega) e1 e2
  unfold fanV
  rw [show ((i + 1 : Fin (m + 2)) : ℕ) = _ from val_succ m i]
  exact this

/-- **The fan polygon** `X, P_0, ..., P_m` (counterclockwise, strictly convex). -/
noncomputable def fanPoly (hm : 1 ≤ m) (hg : 0 < γ) (hmg : (m : ℝ) * γ < Real.pi) : ConvPoly (m + 2) :=
  ⟨fanV m γ, by omega, fan_left m γ hg hmg⟩

/-- Membership in the polygon, edge by edge in `ℕ`-indices. -/
theorem mem_fan_iff (hm : 1 ≤ m) (hg : 0 < γ) (hmg : (m : ℝ) * γ < Real.pi) (x : Plane) :
    x ∈ (fanPoly m γ hm hg hmg).carrier ↔
      ∀ a : ℕ, a ≤ m + 1 → 0 ≤ cross2 (vtx γ (if a = m + 1 then 0 else a + 1) - vtx γ a) (x - vtx γ a) := by
  have base : x ∈ (fanPoly m γ hm hg hmg).carrier ↔
      ∀ i : Fin (m + 2), 0 ≤ cross2 (vtx γ ((i + 1 : Fin (m + 2)) : ℕ) - vtx γ i) (x - vtx γ i) := Iff.rfl
  rw [base]
  constructor
  · intro h a ha
    have := h ⟨a, by omega⟩
    rw [val_succ] at this
    exact this
  · intro h i
    rw [val_succ]
    exact h i (by omega)

/-- Every vertex of the fan lies in the polygon. -/
theorem vtx_mem (hm : 1 ≤ m) (hg : 0 < γ) (hmg : (m : ℝ) * γ < Real.pi) {j : ℕ} (hj : j ≤ m + 1) :
    vtx γ j ∈ (fanPoly m γ hm hg hmg).carrier := by
  rw [mem_fan_iff]
  intro a ha
  by_cases h1 : j = a
  · subst h1; rw [sub_self]; simp [cross2]
  · by_cases h2 : j = (if a = m + 1 then 0 else a + 1)
    · rw [h2, cross2_self]
    · exact (left_nat m γ hg hmg a j ha hj h1 h2).le

end Erdos634.Draft.L32FanN
