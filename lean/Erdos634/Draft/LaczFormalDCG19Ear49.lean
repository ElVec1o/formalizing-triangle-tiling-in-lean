-- Draft/LaczFormalDCG19Ear49.lean -- STEP V (complex layer): ORIENTATION AT A LEXICOGRAPHICALLY MINIMAL VERTEX.  For a simple polygon q (injective vertices, n ≥ 3) whose vertex v = q i is lexicographically minimal
--   and whose neighbours a = q (i-1), b = q (i+1) make a left turn at v (cross (b - v) (a - v) > 0, i.e. a lies strictly left of v -> b), there is a point off the polygon with winding number +1.
--   Proof: e_0 = [v,b] is not vertical (a left of it and re a ≥ re v); a leftward-downward ray from a point just to the RIGHT of e_0 near v avoids q (only e_0, e_{i-1} are near v; q lies in re ≥ re v), so its
--   winding number is 0 (`wind_zero_of_ray`); `wind_jump` then gives +1 on the left.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 48 (2012), Sect. 6), Beeson-Zhang.
import Erdos634.Draft.LaczFormalIIcWN101
import Erdos634.Draft.LaczFormalIIcWN5
import Erdos634.Draft.LaczFormalIIcWN3

open scoped Classical Fin.NatCast
open Complex Filter Topology

namespace Erdos634.Draft.LaczFormal.WN

variable {n : ℕ} [NeZero n]

/-- cross product `u × w`. -/
def crs (u w : ℂ) : ℝ := u.re * w.im - u.im * w.re

theorem crs_real_mul (c : ℝ) (u w : ℂ) : crs u ((c : ℂ) * w) = c * crs u w := by
  unfold crs; simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring

theorem crs_self (d : ℂ) : crs d d = 0 := by unfold crs; ring

theorem crs_add (u w z : ℂ) : crs u (w + z) = crs u w + crs u z := by unfold crs; simp; ring

theorem crs_I (d : ℂ) : crs d (I * d) = d.re ^ 2 + d.im ^ 2 := by
  unfold crs; simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring

theorem re_ge_of_mem_edge (q : Fin n → ℂ) (c : ℝ) (hc : ∀ j, c ≤ (q j).re) {y : ℂ} (hy : y ∈ edgeSet q) : c ≤ y.re := by
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
  obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := (segment_eq_image' ℝ (q j) (q (j + 1))) ▸ hj
  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, zero_mul, sub_zero]
  nlinarith [hc j, hc (j + 1)]

end Erdos634.Draft.LaczFormal.WN
