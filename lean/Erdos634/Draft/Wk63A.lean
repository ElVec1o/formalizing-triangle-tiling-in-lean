import Erdos634.Draft.Wk62P

/-!
# Wk63A: DCG 19 Theorem 3, Case II with `k` even reduces to Case I (atom T3-4 Case II, even part)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3.
Observation (ours, not in the print): if `k gamma = 2 pi` and `k = 2 m` is even then `m gamma = pi`, so Case I with the fan of `m` trapezoids applies, and `P - R = s k = (2 s) m`.
`caseII_even`: labelled polygon with `sum p = sum r + s k`, `k = 2 m`, `m >= 3`, `k gamma = 2 pi`, `gamma != pi/2` has a `TrapDec`.
The odd `k` (`k = 5, 7, 9, ..`) needs the spiral fan of the print (open, later files).
-/

namespace Erdos634.Draft.Wk63

open Erdos634.Draft.Wk62
open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk53
open Erdos634.Draft.Wk38 (TrapDec)

theorem caseII_even (γ δ : ℝ) (hγ0 : 0 < γ) (hδ0 : 0 < δ) (hs : γ + δ = Real.pi) (hne : γ ≠ Real.pi / 2)
    {m : ℕ} (hm : 3 ≤ m) (hkγ : ((2 * m : ℕ) : ℝ) * γ = 2 * Real.pi) (s : ℕ) (A : PolyU γ δ)
    (hA : ∑ j, A.p j = ∑ j, A.r j + s * (2 * m : ℕ)) : ∃ j, TrapDec γ δ (loopRegion A.P) j := by
  have hmγ : (m : ℝ) * γ = Real.pi := by
    have : 2 * ((m : ℝ) * γ) = 2 * Real.pi := by push_cast at hkγ; linarith
    linarith
  refine caseI_induction γ δ hγ0 hδ0 hs hne hm hmγ (2 * s) A ?_
  rw [hA]; push_cast; ring

/-- control: the even reduction needs `m >= 3`: `m = 2` forces `gamma = pi/2`, excluded -/
theorem control_even_m_two (γ : ℝ) (h : ((2 * 2 : ℕ) : ℝ) * γ = 2 * Real.pi) : γ = Real.pi / 2 := by
  push_cast at h; linarith

end Erdos634.Draft.Wk63
