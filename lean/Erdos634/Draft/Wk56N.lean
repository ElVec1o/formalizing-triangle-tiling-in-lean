import Erdos634.Draft.Wk56M

/-!
# Wk56N: DCG 19 Theorem 2 for `n = 8` (`thm2_n8`), and negative controls for the exact tests

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Thm 2: "The same construction (using `α = 2π/8`) shows that `R_8` is the union of 24 similar
symmetric trapezoids."  The print gives no details and the 24-trapezoid claim is the `k = 2` member of the family `C(8, k)`; THIS file proves the geometric half of Theorem 2 for `n = 8`
with the 56-trapezoid member `k = 6`, `x = 1` (`internal notes`), NOT the printed count 24 (the `k = 2` solution `x = 0.11449…` is not in `Z[√2]`; the count is not part of the statement of Thm 2).
* `thm2_n8 : Thm2Stmt 8`.
* Negative controls (the tests are not vacuous): a duplicated piece has no separating edge (`sepSearch pdDup = false`); one scaled piece breaks the area identity (`areaOK` fails).
-/

namespace Erdos634.Draft.Wk56

open Erdos634.Geometry Erdos634.Draft.Wk38 MeasureTheory Q2
open scoped RealInnerProductSpace Pointwise ENNReal

theorem toReal_Aq_pos : 0 < toReal Aq := by
  have hp := sq2_pos
  have : toReal Aq = 16 + 10 * Real.sqrt 2 := by simp [Aq, toReal_mk]
  rw [this]; positivity

theorem thm2_n8 : Thm2Stmt 8 := by
  intro ρ hρ
  have h0 := toReal_Aq_pos
  have hs : 0 < ρ / toReal Aq := div_pos hρ h0
  have := SimTrapDec_smul oct56 hs
  rw [regPoly_smul hs, div_mul_cancel₀ _ h0.ne'] at this
  exact this

/-- search version of the pair test (no certificate table) -/
def sepSearch (pd : Fin 56 → PD) : Bool :=
  (List.finRange 56).all fun i => (List.finRange 56).all fun j =>
    !(decide (i.val < j.val)) || (List.range 8).any (fun e => sepOK (pd i) (pd j) e)

def pdDup : Fin 56 → PD := fun i => if i.val = 0 then pd56 1 else pd56 i

def pdScaled : Fin 56 → PD := fun i => if i.val = 0 then ⟨(pd56 0).d, ⟨4, 0⟩, (pd56 0).ox, (pd56 0).oy⟩ else pd56 i

/-- control: the genuine pieces pass the search version of the separation test -/
theorem sepSearch_pd56 : sepSearch pd56 = true := by decide +kernel
/-- negative control 1: with piece 0 replaced by a copy of piece 1, two pieces coincide and no edge separates them -/
theorem sepSearch_dup : sepSearch pdDup = false := by decide +kernel
/-- negative control 2: scaling piece 0 breaks the area identity -/
theorem area_scaled : decide (sumLam2 pdScaled * ⟨1, 1⟩ = ⟨2944, 2176⟩) = false := by decide +kernel

/-- the pieces are pairwise distinct sets: a decomposition for `n = 8` has at least one piece (control for `SimTrapDec`) -/
theorem thm2_n8_pieces_nonempty (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ (c b h : ℝ) (F : Finset (Set Plane)), 0 < h ∧ 0 < b ∧ 0 < b - 2 * h * c ∧ (∀ T ∈ F, SimTrap c b h T) ∧
      ⋃₀ (F : Set (Set Plane)) = regPoly 8 ρ ∧ F ≠ ∅ := by
  obtain ⟨c, b, h, F, hh, hb, ht, hF, hU, hD⟩ := thm2_n8 ρ hρ
  refine ⟨c, b, h, F, hh, hb, ht, hF, hU, ?_⟩
  intro hFe
  rw [hFe] at hU
  have : (0 : Plane) ∈ regPoly 8 ρ := by
    intro k; simp [hρ.le]
  rw [← hU] at this
  simp at this

end Erdos634.Draft.Wk56
