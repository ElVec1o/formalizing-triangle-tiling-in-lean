-- Draft/LaczFormal4g.lean -- Laczkovich, DCG 19 (1998), LEMMA 11, formal (in the `MSys` minimal-system framework of `LaczFormal4f`):
--   Let S be a system of minimal N, x,y,z > 0 with x+y+z = 1, and t, u two interior rows (indices i, j > n) such that every coordinate is used by t or u (min of the maxes > 0)
--   and some coordinate is used by both (max of the mins > 0).  If D_ij = 0 then  p_i + p_j = q_i + q_j = r_i + r_j.
--   Route (printed): minimality gives a zero in each row, hence rows (p,0,r), (0,q,r) after a permutation; D = 0 gives r_i/p_i + r_j/q_j = 1 and b_i/p_i + b_j/q_j = 1 (8); p_i != q_j leaves
--   the three printed pairs of equations (and their mirror images), each replaceable by ONE equation (2y+z=1, 3y+2z=1, 3y+z=1), lowering N: contradiction (`MSys.not_replace_of_min`).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Lemma 11), Beeson, Beeson-Zhang.
import Erdos634.Draft.LaczFormal4f
import Erdos634.Draft.LaczFormal4d

open scoped BigOperators Classical

namespace Erdos634.Draft.LaczFormal4

set_option maxHeartbeats 1600000

/-- Case `p_i < q_j` of the arithmetic of Lemma 11: only the three printed configurations survive. -/
theorem arith_lt (pi ri bi qj rj bj : ℕ) (hpi : 0 < pi) (hri : 0 < ri) (hqj : 0 < qj) (hrj : 0 < rj)
    (hbi : bi = 1 ∨ bi = 2) (hbj : bj = 1 ∨ bj = 2) (hlt : pi < qj)
    (E1 : pi * qj = ri * qj + rj * pi) (E2 : pi * qj = bi * qj + bj * pi) :
    (pi = 2 ∧ bi = 1 ∧ qj = 4 ∧ bj = 2 ∧ ri = 1 ∧ rj = 2) ∨ (pi = 3 ∧ bi = 2 ∧ qj = 6 ∧ bj = 2 ∧ ri = 1 ∧ rj = 4) ∨
      (pi = 3 ∧ bi = 2 ∧ qj = 6 ∧ bj = 2 ∧ ri = 2 ∧ rj = 2) := by
  rcases hbi with rfl | rfl <;> rcases hbj with rfl | rfl <;>
  · have hp3 : pi ≤ 3 := by nlinarith
    interval_cases pi <;>
    · have hq6 : qj ≤ 6 := by omega
      interval_cases qj <;> omega

/-- The arithmetic of Lemma 11 (equation (8) and its integer form). -/
theorem core11 (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hs : x + y + z = 1)
    (pi ri bi qj rj bj : ℕ) (hpi : 0 < pi) (hri : 0 < ri) (hqj : 0 < qj) (hrj : 0 < rj)
    (hbi : bi = 1 ∨ bi = 2) (hbj : bj = 1 ∨ bj = 2)
    (Ei : (pi : ℝ) * x + ri * z = bi) (Ej : (qj : ℝ) * y + rj * z = bj)
    (hD : (ri : ℤ) * qj + pi * rj = pi * qj) :
    (pi = qj ∧ pi = ri + rj) ∨
    ∃ cx cy cz d b' : ℕ, 0 < d ∧ cx ≠ cy ∧ cx ≠ cz ∧ cy ≠ cz ∧ pi = cx + d ∧ qj = cy + d ∧ ri + rj = cz + d ∧
      (b' = 1 ∨ b' = 2) ∧ (cx : ℝ) * x + cy * y + cz * z = b' := by
  have E1 : pi * qj = ri * qj + rj * pi := by
    have : ((pi * qj : ℕ) : ℤ) = ((ri * qj + rj * pi : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  have E2r : (pi : ℝ) * qj = bi * qj + bj * pi := by
    have h : (pi : ℝ) * qj * (x + y + z) = qj * (pi * x + ri * z) + pi * (qj * y + rj * z) + z * (pi * qj - qj * ri - pi * rj) := by ring
    have hD' : ((pi : ℝ) * qj - qj * ri - pi * rj) = 0 := by
      have : ((ri : ℤ) * qj + pi * rj : ℤ) = pi * qj := hD
      have h2 : (ri : ℝ) * qj + pi * rj = pi * qj := by exact_mod_cast this
      linarith
    rw [hs, Ei, Ej, hD', mul_zero, add_zero] at h
    linarith
  have E2 : pi * qj = bi * qj + bj * pi := by exact_mod_cast E2r
  rcases lt_trichotomy pi qj with hlt | heq | hgt
  · right
    rcases arith_lt pi ri bi qj rj bj hpi hri hqj hrj hbi hbj hlt E1 E2 with
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · refine ⟨0, 2, 1, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl rfl, ?_⟩
      push_cast at Ej ⊢; linarith
    · refine ⟨0, 3, 2, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl rfl, ?_⟩
      push_cast at Ej ⊢; linarith
    · refine ⟨0, 3, 1, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl rfl, ?_⟩
      push_cast at Ej ⊢; linarith
  · left
    subst heq
    refine ⟨rfl, ?_⟩
    have : pi * pi = (ri + rj) * pi := by rw [mul_comm rj pi] at E1; linarith
    exact Nat.eq_of_mul_eq_mul_right hpi this
  · right
    rcases arith_lt qj rj bj pi ri bi hqj hrj hpi hri hbj hbi hgt (by linarith) (by linarith) with
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · refine ⟨2, 0, 1, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl rfl, ?_⟩
      push_cast at Ei ⊢; linarith
    · refine ⟨3, 0, 2, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl rfl, ?_⟩
      push_cast at Ei ⊢; linarith
    · refine ⟨3, 0, 1, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl rfl, ?_⟩
      push_cast at Ei ⊢; linarith

end Erdos634.Draft.LaczFormal4

#print axioms Erdos634.Draft.LaczFormal4.core11
