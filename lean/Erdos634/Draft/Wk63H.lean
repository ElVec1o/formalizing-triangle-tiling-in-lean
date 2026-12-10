import Erdos634.Draft.Wk63G

/-!
# Wk63H: DCG 19 Theorem 3, Case II: adjacent edges of `D` meet only in their common vertex (atom T3-2c, part 7)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3, Case II.
* `CR_eq`: `MX m * MY m' - MY m * MX m' = rho^(m+m') N sin ((m' - m) gamma)`, `N = c^2 + 2 c l cos gamma + l^2 = |c + l e^{i gamma}|^2` (the cross product of two vertices of the short bases about the centre);
* `adjS` (three consecutive short-base vertices), `adjSQ` (`Sv (2h-1), Sv (2h), Qv K`): the line through the centre and the middle vertex has the neighbours strictly on opposite sides (`adj_via`);
* `adj_base_l`, `adj_QK`, `adj_Q0`, `adj_S0`: the four junctions at the base and the radial edge (`adj_line_l/r`, the height `y` and `y - ls`).
-/

namespace Erdos634.Draft.Wk63

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk50 Erdos634.Draft.Wk51 Erdos634.Draft.Wk53
open Erdos634.Draft.Wk61 Real FanDat

noncomputable def NN2 (c l γ : ℝ) : ℝ := c ^ 2 + 2 * c * l * Real.cos γ + l ^ 2

theorem CR_eq (c l γ : ℝ) (m m' : ℕ) :
    MX c l γ m * MY c l γ m' - MY c l γ m * MX c l γ m' = rho c l γ ^ (m + m') * NN2 c l γ * Real.sin (((m' : ℝ) - m) * γ) := by
  unfold MX MY NN2
  have e0 : ((m' : ℝ) - m) * γ = (m' : ℝ) * γ - (m : ℝ) * γ := by ring
  have s1 : Real.sin ((m' : ℝ) * γ - (m : ℝ) * γ) = Real.sin ((m' : ℝ) * γ) * Real.cos ((m : ℝ) * γ) - Real.cos ((m' : ℝ) * γ) * Real.sin ((m : ℝ) * γ) := Real.sin_sub _ _
  have s2 : Real.sin (((m' : ℝ) + 1) * γ - (m : ℝ) * γ) = Real.sin (((m' : ℝ) + 1) * γ) * Real.cos ((m : ℝ) * γ) - Real.cos (((m' : ℝ) + 1) * γ) * Real.sin ((m : ℝ) * γ) := Real.sin_sub _ _
  have s3 : Real.sin ((m' : ℝ) * γ - ((m : ℝ) + 1) * γ) = Real.sin ((m' : ℝ) * γ) * Real.cos (((m : ℝ) + 1) * γ) - Real.cos ((m' : ℝ) * γ) * Real.sin (((m : ℝ) + 1) * γ) := Real.sin_sub _ _
  have s4 : Real.sin (((m' : ℝ) + 1) * γ - ((m : ℝ) + 1) * γ) = Real.sin (((m' : ℝ) + 1) * γ) * Real.cos (((m : ℝ) + 1) * γ) - Real.cos (((m' : ℝ) + 1) * γ) * Real.sin (((m : ℝ) + 1) * γ) := Real.sin_sub _ _
  have d2 : ((m' : ℝ) + 1) * γ - (m : ℝ) * γ = ((m' : ℝ) * γ - (m : ℝ) * γ) + γ := by ring
  have d3 : (m' : ℝ) * γ - ((m : ℝ) + 1) * γ = ((m' : ℝ) * γ - (m : ℝ) * γ) - γ := by ring
  have d4 : ((m' : ℝ) + 1) * γ - ((m : ℝ) + 1) * γ = (m' : ℝ) * γ - (m : ℝ) * γ := by ring
  rw [d2, Real.sin_add] at s2
  rw [d3, Real.sin_sub] at s3
  rw [d4] at s4
  rw [e0, pow_add]
  have key : Real.sin ((m' : ℝ) * γ - (m : ℝ) * γ) = Real.sin ((m' : ℝ) * γ) * Real.cos ((m : ℝ) * γ) - Real.cos ((m' : ℝ) * γ) * Real.sin ((m : ℝ) * γ) := s1
  -- eliminate the shifted sines through the four relations
  linear_combination (-(rho c l γ ^ m * rho c l γ ^ m' * c ^ 2)) * s1 + (-(rho c l γ ^ m * rho c l γ ^ m' * c * l)) * s2
    + (-(rho c l γ ^ m * rho c l γ ^ m' * c * l)) * s3 + (-(rho c l γ ^ m * rho c l γ ^ m' * l ^ 2)) * s4

end Erdos634.Draft.Wk63
