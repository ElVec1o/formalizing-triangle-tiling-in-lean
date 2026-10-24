import Mathlib
import Erdos634.Draft.LaczFormal2B6H

/-!
# DCG 48 (2012), Lemma 3.8, the isosceles right triangle: the sides of the rectangle are commensurable

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (DCG 48 (2012), Lemma 3.8; Combinatorica 10 (1990), Theorem 2), Beeson-Zhang.
`isosceles_rect`: a `CongruentRegionDissection` of `Rect W H` (`W` rational) with model angles `(pi/4, pi/2, pi/4)` at the vertices
`0, 1, 2` has `H` rational.  Via `L1990R.H_mem` (every vertex coordinate lies in `cotFieldOf model`, a hypothesis-free version of
the printed use of [1, Theorem 2], resting on `L1990F6c.abscissas_in_field`), and `cotFieldOf model = Q` here (`cot pi/4 = 1`,
`cot pi/2 = 0`).
-/

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.RegionDissection Erdos634.Laczkovich.L1990L
  Erdos634.Laczkovich.L1990N

namespace Erdos634.Laczkovich.L2B6J

theorem cotField_isosceles : Erdos634.Laczkovich.L1990A.cotField (Real.pi / 4) (Real.pi / 2) (Real.pi / 4)
    ≤ (Rat.castHom ℝ).fieldRange := by
  unfold Erdos634.Laczkovich.L1990A.cotField
  rw [Subfield.closure_le]
  intro x hx
  have h1 : Erdos634.Laczkovich.L1990A.lcot (Real.pi / 4) = 1 := by
    unfold Erdos634.Laczkovich.L1990A.lcot
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
    exact div_self (by positivity)
  have h2 : Erdos634.Laczkovich.L1990A.lcot (Real.pi / 2) = 0 := by
    unfold Erdos634.Laczkovich.L1990A.lcot
    simp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · rw [h1]; exact ⟨1, by simp⟩
  · rw [h2]; exact ⟨0, by simp⟩
  · rw [h1]; exact ⟨1, by simp⟩

theorem isosceles_rect {N : ℕ} (C : CongruentRegionDissection N) {W H : ℝ} (hW : 0 < W) (hH : 0 < H)
    (hreg : C.region = Rect W H) (h0 : angleAt C.model 0 = Real.pi / 4) (h1 : angleAt C.model 1 = Real.pi / 2)
    (q : ℚ) (hq : W = q) : ∃ r : ℚ, H = r := by
  have hsum := Erdos634.Laczkovich.L2B6H.angleAt_sum' C.model
  have h2 : angleAt C.model 2 = Real.pi / 4 := by linarith
  have hF : cotFieldOf C.model = Erdos634.Laczkovich.L1990A.cotField (Real.pi / 4) (Real.pi / 2) (Real.pi / 4) :=
    Erdos634.Laczkovich.L1990V.cotFieldOf_eq C.model _ _ _ h0 h1 h2
  have hWF : W ∈ cotFieldOf C.model := by
    rw [hq]; exact SubfieldClass.ratCast_mem _ q
  have hHF := Erdos634.Laczkovich.L1990R.H_mem C hW hH hreg hWF
  rw [hF] at hHF
  obtain ⟨r, hr⟩ := cotField_isosceles hHF
  exact ⟨r, by simpa using hr.symm⟩

end Erdos634.Laczkovich.L2B6J

#print axioms Erdos634.Laczkovich.L2B6J.isosceles_rect
