import Mathlib
import Erdos634.Draft.BRPFOwn4m
import Erdos634.Draft.BRPFApex6

/-!
# BRPFOwn4n: the printed route, UNCONDITIONAL (apex fan from the build, `BRPFApex6.apex_fan`)  (NOTE/UNAUDITED)
Credit: Michael Beeson and Rosu (arXiv 2607.23453 v3, Lemmas 23-36, Theorems 37, 42), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
-/

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.Draft.TheoremPConditional Erdos634.Draft.LaczFormal Erdos634.BaseBetaTargetCoord
  Erdos634.Draft.BRPFG Erdos634.Draft.BRPFF

namespace Erdos634.Draft.BRPFOwn4n

/-- Printed Theorem 37, unconditional (apex fan from `BRPFApex6.apex_fan`).  Hypotheses unsatisfiable by Theorem 37 itself (this is the proof-by-contradiction step; the conclusion is `False`/the hypotheses describe the tiling Theorem 37 excludes). Sanity: `BRPFW4S7Pos.endW44` shows the apex end hypothesis fires on the real 44-tiling (j = 2). -/
theorem thm37_printed {N : ℕ} (k m : ℕ) (hm : 1 ≤ m) (hmk : m < k) (hco : Nat.Coprime m k) (D₀ : CongruentDissection N)
    (τ : Equiv.Perm (Fin 3))
    (h1 : dist (D₀.target.pts (τ 1)) (D₀.target.pts (τ 2)) = (k : ℝ) ^ 3)
    (h2 : dist (D₀.target.pts (τ 2)) (D₀.target.pts (τ 0)) = (k : ℝ) ^ 3)
    (h3 : dist (D₀.target.pts (τ 0)) (D₀.target.pts (τ 1)) = (m : ℝ) * (3 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2))
    (hMod : Erdos634.Draft.FDBBaseBetaE1.HasSides D₀.model ((m : ℝ) * k) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((k : ℝ) ^ 2)) : False :=
  Erdos634.Draft.BRPFW4.thm37_printed_cond' Erdos634.Draft.BRPFW4.apex_fan k m hm hmk hco D₀ τ h1 h2 h3 hMod

theorem leaf_iso6_printed (N : ℕ) (D : CongruentDissection N) (α β : ℝ) (hα : IrrPi α) (h3 : 3 * α + 2 * β = Real.pi)
    (ht : TileAngles D α β (2 * α + β)) (hg : TgtAngles D β β (3 * α)) : Excl N :=
  Erdos634.Draft.BRPFOwn4m.leaf_iso6_printed Erdos634.Draft.BRPFW4.apex_fan N D α β hα h3 ht hg

theorem prime_tilings_own_route_printed {N : ℕ} (hN : N.Prime) :
    Nonempty (CongruentDissection N) ↔ (N = 2 ∨ N = 3 ∨ N % 4 = 1) :=
  Erdos634.Draft.BRPFOwn4m.prime_tilings_own_route_printed Erdos634.Draft.BRPFW4.apex_fan hN

end Erdos634.Draft.BRPFOwn4n

#print axioms Erdos634.Draft.BRPFOwn4n.thm37_printed
#print axioms Erdos634.Draft.BRPFOwn4n.prime_tilings_own_route_printed
