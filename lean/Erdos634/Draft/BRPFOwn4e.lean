import Mathlib
import Erdos634.Draft.BRPFOwn4d

/-!
# BRPFOwn4e: the exact statement of the APEX FAN needed for the printed Theorem 37 (proved in `BRPFApex6.apex_fan`)  (NOTE/UNAUDITED)
Credit: Michael Beeson and Rosu (arXiv 2607.23453 v3, proof of Theorem 37: "By Lemma 23, there are three tiles at vertex B, each with angle alpha at B.  Then the outer two have their c edges on AB and BC, and their b edges against the middle tile.
Without loss of generality the c edge of the middle tile is at the west, against the b edge of the western tile at B.  ... we can apply Lemma 34 to the side AB, since the tile at B adjacent to AB has its alpha angle at B and the adjacent tile has a c edge against its b edge.").
`ApexEnd D k m B d`: the printed end hypothesis of Lemma 34 at the apex `B`, for the leg leaving `B` in the unit direction `d`: every tile `R` with its alpha angle at `B` and its `c` edge along `d` has a neighbour `T'` with a vertex at `B` and an `a` or `c` edge on the ray along `R`'s `b` edge.
`ApexFanStmt`: in an `N`-tiling of the isosceles-beta triangle `(k^3, k^3, m (3k^2 - m^2))` by the tile `(km, k^2 - m^2, k^2)` (apex `tau 2`, base corners `tau 0`, `tau 1`), the end hypothesis holds at the apex for at least one of the two legs.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.Draft.SideRun

namespace Erdos634.Draft.BRPFW4

variable {N : ℕ}

/-- the printed end hypothesis of Lemma 34 at the vertex `B`, for the side leaving `B` in the unit direction `d` -/
def ApexEnd (D : CongruentDissection N) (k m : ℕ) (B d : Plane) : Prop :=
  ∀ (i₀ : Fin N) (E W : Plane), HasV D i₀ B E W → dist W B = (k : ℝ) ^ 2 - (m : ℝ) ^ 2 →
    E = B + ((k : ℝ) ^ 2) • d → (D.tile i₀).localAngle B = alphaT m k →
    ∃ T' : Fin N, T' ≠ i₀ ∧ ∃ (X Y : Plane) (t : ℝ), 0 < t ∧ HasV D T' B X Y ∧ X = B + t • (W - B) ∧
      (dist X B = (m : ℝ) * k ∨ dist X B = (k : ℝ) ^ 2)

/-- **The apex fan** (proved in `BRPFApex6.apex_fan`): one of the two legs of the isosceles-beta triangle satisfies the printed end hypothesis at the apex.  Hypotheses unsatisfiable by Theorem 37 itself (this is the proof-by-contradiction step; the conclusion is `False`/the hypotheses describe the tiling Theorem 37 excludes). Sanity: `BRPFW4S7Pos.endW44` shows the apex end hypothesis fires on the real 44-tiling (j = 2). -/
def ApexFanStmt : Prop :=
  ∀ (N : ℕ) (D₀ : CongruentDissection N) (k m : ℕ), 1 ≤ m → m < k → Nat.Coprime m k →
    Erdos634.Draft.FDBBaseBetaE1.HasSides D₀.model ((m : ℝ) * k) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((k : ℝ) ^ 2) →
    ∀ τ : Equiv.Perm (Fin 3),
      dist (D₀.target.pts (τ 1)) (D₀.target.pts (τ 2)) = (k : ℝ) ^ 3 →
      dist (D₀.target.pts (τ 2)) (D₀.target.pts (τ 0)) = (k : ℝ) ^ 3 →
      dist (D₀.target.pts (τ 0)) (D₀.target.pts (τ 1)) = (m : ℝ) * (3 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2) →
      ApexEnd D₀ k m (D₀.target.pts (τ 2)) (((1 : ℝ) / (k : ℝ) ^ 3) • (D₀.target.pts (τ 0) - D₀.target.pts (τ 2))) ∨
      ApexEnd D₀ k m (D₀.target.pts (τ 2)) (((1 : ℝ) / (k : ℝ) ^ 3) • (D₀.target.pts (τ 1) - D₀.target.pts (τ 2)))

end Erdos634.Draft.BRPFW4
