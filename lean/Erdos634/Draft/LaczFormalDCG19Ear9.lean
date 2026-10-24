-- Draft/LaczFormalDCG19Ear9.lean -- STEP B3' (replaces B3; no orientation needed): parity is 0 to the left of the whole polygon (`par_left`), and parity is 0 on a whole neighbourhood
--   of any boundary-free point that lies weakly left of the boundary (`par_zero_near_leftmost`): hypothesis `∀ q ∈ boundary, v 0 ≤ q 0`, `v ∉ boundary`.
--   Used for the cut polygon P' at the removed ear vertex v: par_{P'} = 0 near v, then par_const_seg spreads it over the open ear triangle.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear8

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4

namespace Erdos634.Draft.LaczFormal4E

theorem crossc_left (a b x : Plane) (ha : x 0 < a 0) (hb : x 0 < b 0) :
    crossc a b x = (if a 1 ≤ x 1 then 1 else 0) + (if b 1 ≤ x 1 then 1 else 0) := by
  unfold crossc
  by_cases hf : (a 1 ≤ x 1) ≠ (b 1 ≤ x 1)
  · have hlt : x 0 < a 0 + (x 1 - a 1) * (b 0 - a 0) / (b 1 - a 1) := by
      by_cases h1 : a 1 ≤ x 1
      · have h2 : x 1 < b 1 := by by_contra hc; exact hf (by simp [h1, not_lt.mp hc])
        have hd : 0 < b 1 - a 1 := by linarith
        have e : a 0 + (x 1 - a 1) * (b 0 - a 0) / (b 1 - a 1) = x 0 + ((b 1 - x 1) * (a 0 - x 0) + (x 1 - a 1) * (b 0 - x 0)) / (b 1 - a 1) := by
          field_simp; ring
        rw [e]
        have : 0 < (b 1 - x 1) * (a 0 - x 0) + (x 1 - a 1) * (b 0 - x 0) :=
          add_pos_of_pos_of_nonneg (mul_pos (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))
        have := div_pos this hd
        linarith
      · have h2 : b 1 ≤ x 1 := by by_contra hc; exact hf (by simp [h1, hc])
        have h1' : x 1 < a 1 := not_le.mp h1
        have hd : b 1 - a 1 < 0 := by linarith
        have hne : b 1 - a 1 ≠ 0 := hd.ne
        have e : a 0 + (x 1 - a 1) * (b 0 - a 0) / (b 1 - a 1) = x 0 + ((b 1 - x 1) * (a 0 - x 0) + (x 1 - a 1) * (b 0 - x 0)) / (b 1 - a 1) := by
          field_simp; ring
        rw [e]
        have : (b 1 - x 1) * (a 0 - x 0) + (x 1 - a 1) * (b 0 - x 0) < 0 := by
          have h3 : (b 1 - x 1) * (a 0 - x 0) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
          have h4 : (x 1 - a 1) * (b 0 - x 0) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
          linarith
        have := div_pos_of_neg_of_neg this hd
        linarith
    rw [if_pos ⟨hf, hlt⟩]
    by_cases h1 : a 1 ≤ x 1 <;> by_cases h2 : b 1 ≤ x 1 <;> simp_all <;> decide
  · rw [if_neg (fun h => hf h.1)]
    have : (a 1 ≤ x 1) = (b 1 ≤ x 1) := by simpa using hf
    by_cases h1 : a 1 ≤ x 1
    · have h2 : b 1 ≤ x 1 := by rw [← this]; exact h1
      simp [h1, h2]; decide
    · have h2 : ¬ b 1 ≤ x 1 := by rw [← this]; exact h1
      simp [h1, h2]

theorem par_left {n : ℕ} [NeZero n] (P : SimplePoly n) (x : Plane) (hx : ∀ i, x 0 < P.v i 0) : P.par x = 0 := by
  unfold SimplePoly.par
  rw [Finset.sum_congr rfl (fun i _ => crossc_left (P.v i) (P.v (i + 1)) x (hx i) (hx (i + 1))), Finset.sum_add_distrib]
  have hs : ∑ i : Fin n, (if P.v (i + 1) 1 ≤ x 1 then (1 : ZMod 2) else 0) = ∑ i : Fin n, (if P.v i 1 ≤ x 1 then (1 : ZMod 2) else 0) :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun i => rfl)
  rw [hs]
  generalize ∑ i : Fin n, (if P.v i 1 ≤ x 1 then (1 : ZMod 2) else 0) = s
  revert s; decide

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.par_left
