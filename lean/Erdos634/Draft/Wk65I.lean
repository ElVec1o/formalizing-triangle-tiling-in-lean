import Mathlib
import Erdos634.Draft.Wk65H
import Erdos634.Draft.Wk65W

/-!
# Wk65I: DCG 19 Theorem 3 for a counterclockwise polygon, modulo the single residual `ElongBad`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998), Theorem 3.
`thm3_ccw_final`: for a ccw `SimpleLoop (m + 3)` with proper corners and a regular similar-triangle dissection of `loopRegion P`, either the conclusion of Theorem 3 holds
(an angle `theta` of `P`, `TrapDec theta (pi - theta)`), or `ElongBad P`: every angle is a multiple of `pi/3` and, with the labels `elongP/elongR`, `P < R`
(then every angle is `pi/3` or `5 pi/3`: atom T3-6b, open).
-/

namespace Erdos634.Draft.Wk65

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.RegionDissection
open Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48
open Erdos634.Draft.LaczFormal.RG
open Erdos634.Draft.Wk25Shoe (shoe)
open Erdos634.Draft.Wk38 (TrapDec)

def ElongBad {n : ℕ} [NeZero n] (P : SimpleLoop n) : Prop :=
  ∃ c : Fin n → ℕ, (∀ j, intAngle P.v j = (c j : ℝ) * (Real.pi / 3)) ∧ ∑ j, elongP (c j) < ∑ j, elongR (c j)

theorem thm3_ccw_final {m N : ℕ} (P : SimpleLoop (m + 3)) (hs : 0 < shoe P.v)
    (hcorner : ∀ i : Fin (m + 3), oriP (P.v (i - 1)) (P.v i) (P.v (i + 1)) ≠ 0)
    (D : SimRD N) (hreg : D.region = loopRegion P)
    (idx : Fin N → Equiv.Perm (Fin 3)) (hidxA : ∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v)
    (hirr : ¬ Irregular D idx) :
    (∃ (θ : ℝ) (k : ℕ), (∃ j, intAngle P.v j = θ) ∧ TrapDec θ (Real.pi - θ) (loopRegion P) k) ∨ ElongBad P := by
  rcases thm3_ccw P hs hcorner D hreg idx hidxA hirr with h | ⟨c, hc⟩
  · exact Or.inl h
  · by_cases hRP : ∑ j, elongR (c j) ≤ ∑ j, elongP (c j)
    · exact Or.inl (thm3_elong_ge P hs hcorner c hc hRP)
    · exact Or.inr ⟨c, hc, by omega⟩

theorem hex_final :
    (∃ (θ : ℝ) (k : ℕ), (∃ j, intAngle hexLoop.v j = θ) ∧ TrapDec θ (Real.pi - θ) (loopRegion hexLoop) k) ∨ ElongBad hexLoop :=
  thm3_ccw_final hexLoop Erdos634.Draft.Wk27L12Wit.hex_shoe Erdos634.Laczkovich.L1990NC3.hexLoop_corner DL
    DL_region_eq_loopRegion idxW idxW_ok not_irregular_W

end Erdos634.Draft.Wk65

#print axioms Erdos634.Draft.Wk65.thm3_ccw_final
