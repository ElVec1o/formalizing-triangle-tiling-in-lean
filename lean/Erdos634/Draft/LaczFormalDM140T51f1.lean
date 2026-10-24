import Mathlib
import Erdos634.Draft.LaczFormal23W

/-!
# Laczkovich, Discrete Math. 140 (1995) Thm 5.1, ingredient C1: cotangents of target angles lie in the cotangent field of the model

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (DM 140 (1995) Thm 5.1; Combinatorica 10 (1990)), Beeson-Zhang.

`lcot_mem_of_combo`: if `theta = sum_l c_l m_l` (integers `c_l`, `m_l` the model angles) and `0 < theta < pi`, then `lcot theta`
lies in `cotFieldS (range m)`.  This is what makes the three corner angles of a triangular target `T` (integer combinations of the
model angles, by the tile identity) have cotangent in the field, so that the vertex coordinates of the target lie in it (C2).
Witness: model `(pi/3, pi/3, pi/3)`, `theta = 2 pi / 3`.
-/

open Erdos634.Laczkovich.L1990A (lcot DirOK cot_mem_of_mem_closure lcot_pi_three lcot_two_pi_three)
open Erdos634.Laczkovich.L23W (cotFieldS S_dirOK)

namespace Erdos634.Draft.LaczFormal.T51f1

theorem combo_mem_closure (m : Fin 3 → ℝ) (c : Fin 3 → ℤ) :
    (∑ l, (c l : ℝ) * m l) ∈ AddSubgroup.closure (Set.range m ∪ {Real.pi}) := by
  refine AddSubgroup.sum_mem _ (fun l _ => ?_)
  have : (c l : ℝ) * m l = c l • m l := by simp [zsmul_eq_mul]
  rw [this]
  exact AddSubgroup.zsmul_mem (AddSubgroup.closure (Set.range m ∪ {Real.pi})) (AddSubgroup.subset_closure (Or.inl ⟨l, rfl⟩)) _

/-- **C1.** Cotangent of an integer combination of the model angles (strictly between `0` and `pi`) lies in the cotangent field. -/
theorem lcot_mem_of_combo (m : Fin 3 → ℝ) (c : Fin 3 → ℤ) (h0 : 0 < ∑ l, (c l : ℝ) * m l)
    (h1 : ∑ l, (c l : ℝ) * m l < Real.pi) :
    lcot (∑ l, (c l : ℝ) * m l) ∈ cotFieldS (Set.range m) := by
  have h := cot_mem_of_mem_closure (cotFieldS (Set.range m)) (Set.range m)
    (S_dirOK (Set.range m)) _ (combo_mem_closure m c)
  rcases h with h | h
  · exact absurd h (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi h0 h1))
  · exact h

/-- Witness: model `(pi/3,pi/3,pi/3)`, `theta = 2 pi/3 = 2 * (pi/3)`; the cotangent `-(sqrt 3 / 3)` is in the field
and the hypotheses are satisfied. -/
theorem lcot_witness :
    ∃ (m : Fin 3 → ℝ) (c : Fin 3 → ℤ), (∀ l, 0 < m l) ∧ ∑ l, m l = Real.pi ∧
      0 < ∑ l, (c l : ℝ) * m l ∧ ∑ l, (c l : ℝ) * m l < Real.pi ∧
      lcot (∑ l, (c l : ℝ) * m l) = -(Real.sqrt 3 / 3) ∧
      lcot (∑ l, (c l : ℝ) * m l) ∈ cotFieldS (Set.range m) := by
  have hpi := Real.pi_pos
  have hsum : (∑ l : Fin 3, (fun _ => Real.pi / 3) l) = Real.pi := by simp [Fin.sum_univ_three]; ring
  have hc : (∑ l : Fin 3, (((![2, 0, 0] : Fin 3 → ℤ) l : ℤ) : ℝ) * (fun _ : Fin 3 => Real.pi / 3) l)
      = 2 * Real.pi / 3 := by simp [Fin.sum_univ_three]; ring
  refine ⟨fun _ => Real.pi / 3, ![2, 0, 0], fun _ => by positivity, hsum, ?_, ?_, ?_, ?_⟩
  · rw [hc]; positivity
  · rw [hc]; linarith
  · rw [hc]; exact lcot_two_pi_three
  · exact lcot_mem_of_combo _ _ (by rw [hc]; positivity) (by rw [hc]; linarith)

end Erdos634.Draft.LaczFormal.T51f1
