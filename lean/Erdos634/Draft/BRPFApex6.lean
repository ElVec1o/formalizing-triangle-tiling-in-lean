import Mathlib
import Erdos634.Draft.BRPFApex5

/-!
# BRPFApex6: the apex fan `ApexFanStmt`  (NOTE/UNAUDITED)
Credit: Michael Beeson and Rosu (arXiv 2607.23453 v3, proof of Theorem 37), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
`apex_fan : ApexFanStmt` (statement of `BRPFOwn4e`): for an `N`-dissection of the isosceles-beta triangle `(k^3, k^3, m (3k^2 - m^2))` by the tile `(km, k^2 - m^2, k^2)`, the printed end hypothesis of Lemma 34 holds at the apex for at least one of the two legs.
Proof: orient the legs so that `cross (P - B) (Q - B) > 0` (the other orientation is the same with the two base corners exchanged), `BRPFApex5.apex_oriented`.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.SideRun

namespace Erdos634.Draft.BRPFW4

/-- The apex fan (statement `ApexFanStmt` of `BRPFOwn4e`).  Printed Lemmas 35 and 36 are NOT used on this route: the end hypothesis `ApexEnd` is vacuous for an outer tile whose `b` edge lies on the leg (this removes the printed use of Lemma 36), and no target-length hypothesis of Lemma 35 is needed.  Hypotheses unsatisfiable by Theorem 37 itself (this is the proof-by-contradiction step; the conclusion is `False`/the hypotheses describe the tiling Theorem 37 excludes). Sanity: `BRPFW4S7Pos.endW44` shows the apex end hypothesis fires on the real 44-tiling (j = 2). -/
theorem apex_fan : ApexFanStmt := by
  intro N D₀ k m hm hmk hco hMod τ h1 h2 h3
  have hne := Erdos634.Draft.BRPFCInst.tile_cross_ne D₀.target (k := τ 2) (m := τ 0) (j := τ 1)
    (τ.injective.ne (by decide)).symm (τ.injective.ne (by decide)).symm (τ.injective.ne (by decide))
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · -- the opposite orientation: exchange the two base corners
    set τ' : Equiv.Perm (Fin 3) := (Equiv.swap (0 : Fin 3) 1).trans τ with hτ'
    have e0 : τ' 0 = τ 1 := by simp [hτ', Equiv.swap_apply_left]
    have e1 : τ' 1 = τ 0 := by simp [hτ', Equiv.swap_apply_right]
    have e2 : τ' 2 = τ 2 := by
      simp [hτ', Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1)]
    have g1 : dist (D₀.target.pts (τ' 1)) (D₀.target.pts (τ' 2)) = (k : ℝ) ^ 3 := by
      rw [e1, e2, dist_comm]; exact h2
    have g2 : dist (D₀.target.pts (τ' 2)) (D₀.target.pts (τ' 0)) = (k : ℝ) ^ 3 := by
      rw [e0, e2, dist_comm]; exact h1
    have g3 : dist (D₀.target.pts (τ' 0)) (D₀.target.pts (τ' 1)) = (m : ℝ) * (3 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2) := by
      rw [e0, e1, dist_comm]; exact h3
    have gs : 0 < cross (D₀.target.pts (τ' 0) - D₀.target.pts (τ' 2)) (D₀.target.pts (τ' 1) - D₀.target.pts (τ' 2)) := by
      rw [e0, e1, e2]
      have : cross (D₀.target.pts (τ 1) - D₀.target.pts (τ 2)) (D₀.target.pts (τ 0) - D₀.target.pts (τ 2)) =
          - cross (D₀.target.pts (τ 0) - D₀.target.pts (τ 2)) (D₀.target.pts (τ 1) - D₀.target.pts (τ 2)) := by
        simp [cross]; ring
      rw [this]; linarith
    have := apex_oriented D₀ m k hm hmk hMod τ' g1 g2 g3 gs
    rw [e0, e1, e2] at this
    exact this.symm
  · exact apex_oriented D₀ m k hm hmk hMod τ h1 h2 h3 hpos

end Erdos634.Draft.BRPFW4

#print axioms Erdos634.Draft.BRPFW4.apex_fan
