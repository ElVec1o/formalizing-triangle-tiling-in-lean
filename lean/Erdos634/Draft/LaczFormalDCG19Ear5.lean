-- Draft/LaczFormalDCG19Ear5.lean -- STEP B2b (core) of `thm4_simple_polygon`: per-edge cancellation for GENERAL segment constancy of the even-odd parity.
--   `Hh x y p` = the leftward ray from `p` crosses the half-open segment [x,y) (x.2 ≤ y.2).  For an edge (a,b) strictly separated from the segment [x,y]
--   (by the line xy or by the line ab): crossR a b x + crossR a b y = Hh x y a + Hh x y b.  Summed over a closed polygon the right side cancels (each vertex twice),
--   giving par x = par y for every segment avoiding the boundary (next file).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear1

open scoped Classical

namespace Erdos634.Draft.LaczFormal4E

/-- The leftward ray from `p` crosses the half-open segment `[x, y)` (for `x.2 ≤ y.2`), equivalently `p` lies in the strip `(x.2, y.2]` right of the line `xy`. -/
noncomputable def Hh (x y p : ℝ × ℝ) : ZMod 2 := if ((p.2 ≤ x.2) ≠ (p.2 ≤ y.2)) ∧ ori x y p < 0 then 1 else 0

theorem ori_rel (a b x y : ℝ × ℝ) : ori x y a + ori a b x = ori x y b + ori a b y := by unfold ori; ring

theorem ori_I1 (a b x y : ℝ × ℝ) : ori a b x * (y.2 - x.2) = -((b.2 - x.2) * ori x y a + (x.2 - a.2) * ori x y b) := by unfold ori; ring
theorem ori_I2 (a b x y : ℝ × ℝ) : ori a b y * (y.2 - x.2) = -((b.2 - y.2) * ori x y a + (y.2 - a.2) * ori x y b) := by unfold ori; ring

set_option maxHeartbeats 8000000 in
theorem edge_cancel (a b x y : ℝ × ℝ) (hxy : x.2 ≤ y.2)
    (hsep : (0 < ori x y a ∧ 0 < ori x y b) ∨ (ori x y a < 0 ∧ ori x y b < 0) ∨ (0 < ori a b x ∧ 0 < ori a b y) ∨ (ori a b x < 0 ∧ ori a b y < 0) ∨
      (a.2 ≤ x.2 ∧ b.2 ≤ x.2) ∨ (y.2 < a.2 ∧ y.2 < b.2)) :
    crossR a b x + crossR a b y = Hh x y a + Hh x y b := by
  have hrel := ori_rel a b x y
  have I1 := ori_I1 a b x y
  have I2 := ori_I2 a b x y
  unfold Hh
  rw [crossR_val a b x, crossR_val a b y]
  rcases lt_trichotomy (ori a b x) 0 with h1 | h1 | h1 <;>
  rcases lt_trichotomy (ori a b y) 0 with h2 | h2 | h2 <;>
  rcases lt_trichotomy (ori x y a) 0 with h3 | h3 | h3 <;>
  rcases lt_trichotomy (ori x y b) 0 with h4 | h4 | h4 <;>
  (try (exfalso; rcases hsep with h | h | h | h | h | h <;> linarith [h.1, h.2])) <;>
  by_cases pa : a.2 ≤ x.2 <;> by_cases pb : b.2 ≤ x.2 <;> by_cases qa : a.2 ≤ y.2 <;> by_cases qb : b.2 ≤ y.2 <;>
  (try (exfalso; linarith)) <;>
  (try (exfalso; rcases hsep with h | h | h | h | h | h <;> linarith [h.1, h.2])) <;>
  simp only [pa, pb, qa, qb, if_true, if_false, h1, h2, h3, h4, lt_irrefl, not_lt.mpr h1.le, not_lt.mpr h2.le, not_lt.mpr h3.le, not_lt.mpr h4.le, h1.le, h2.le, h3.le, h4.le] <;>
  (try simp) <;>
  (try decide) <;>
  (try (exfalso; (try simp only [not_le] at pa pb qa qb); nlinarith [hrel, I1, I2]))

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.edge_cancel
