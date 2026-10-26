import Mathlib
import Erdos634.Draft.BeesonOther633A

/-!
# B633NL10: Proposition 10 of Beeson-Laczkovich-Zhang as ONE printed statement (audit gap G4)

NOTE, UNAUDITED.  Credit: Beeson, Laczkovich, Zhang (Prop 10); Beeson-Rosu, Bonfioli, Paliy, Herdt.
For a tile `(alpha, beta, gamma)` with `alpha, beta > 0` and `alpha + beta = pi/3` or `2 pi/3` (so `gamma = 2pi/3` or `pi/3`):
(a) the tile is commensurable iff (1) `sqrt 3 sin alpha`, `cos alpha` rational (`Cond1`);  (b) (1) iff (2) `sqrt 3 tan(alpha/2)` rational (`Cond2`);
(c) with `t = tan(alpha/2)/sqrt 3`: `cos alpha = (1-3t^2)/(1+3t^2)`, `sin alpha = 2 sqrt 3 t/(1+3t^2)` (formula (3));
(d) `0 < t < 1/3` in the case `alpha + beta = pi/3` only (formula (4); in the case `2pi/3` it is not claimed).
-/

open Real Erdos634.Draft.BeesonOther633A

namespace Erdos634.Draft.B633NL10

theorem prop10 {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hs : α + β = π / 3 ∨ α + β = 2 * π / 3) :
    (Comm α β ↔ Cond1 α) ∧ (Cond1 α ↔ Cond2 α) ∧
    (∀ t : ℝ, t = tan (α / 2) / √3 →
      cos α = (1 - 3 * t ^ 2) / (1 + 3 * t ^ 2) ∧ sin α = 2 * √3 * t / (1 + 3 * t ^ 2)) ∧
    (α + β = π / 3 → 0 < tan (α / 2) / √3 ∧ tan (α / 2) / √3 < 1 / 3) := by
  have hpi := pi_pos
  have hlt : α < π := by rcases hs with h | h <;> linarith
  exact ⟨prop10_comm_iff hs, prop10_cond_iff hα hlt, fun t ht => prop10_formula3 hα hlt ht,
    fun h => prop10_bounds hα hβ h⟩

end Erdos634.Draft.B633NL10

#print axioms Erdos634.Draft.B633NL10.prop10
