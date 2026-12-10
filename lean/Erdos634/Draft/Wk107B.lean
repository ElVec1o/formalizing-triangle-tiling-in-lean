import Erdos634.Draft.Wk107A
import Erdos634.Draft.LaczFormalThm21cs

/-!
# Wk107B: the instance of `Wk107A` satisfies printed case (v) in full, including central symmetry

NOTE, UNAUDITED beyond the build.  Credit: Miklos Laczkovich (DCG 48 (2012), Theorem 2.1).
`Concl5P` records the side periodicity but not geometric central symmetry; here the latter is added for `oct4` (`CS.Concl5G`).
-/

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement
open Erdos634.Draft.LaczFormal.RG (concl5P_to_concl5)
open Erdos634.Draft.LaczFormal.CS (CentrallySymmetric Concl5G centrallySymmetric_of_concl5)
open Erdos634.Draft.Wk89 (al be)

namespace Erdos634.Draft.Wk107

/-- A regular tiling of `oct4` with labels `(α₀, β₀, π/4)`, for which printed (v) holds including central symmetry. -/
theorem oct4_satisfies_printed_v : ∃ (N : ℕ) (T : PolyTiling N 8), T.P = oct4 ∧ RegularPQ T.C ∧
    angleAt T.C.model 0 = al ∧ angleAt T.C.model 1 = be ∧ angleAt T.C.model 2 = Real.pi / 4 ∧ Concl5G T.C T.P := by
  obtain ⟨N, T, hP, hreg, g0, g1, g2, h5⟩ := oct4_tiling
  exact ⟨N, T, hP, hreg, g0, g1, g2, h5, centrallySymmetric_of_concl5 (concl5P_to_concl5 h5)⟩

theorem oct4_centrallySymmetric : CentrallySymmetric oct4 := by
  obtain ⟨N, T, hP, -, -, -, -, h⟩ := oct4_satisfies_printed_v
  rw [← hP]; exact h.2

end Erdos634.Draft.Wk107

#print axioms Erdos634.Draft.Wk107.oct4_satisfies_printed_v
#print axioms Erdos634.Draft.Wk107.oct4_centrallySymmetric
