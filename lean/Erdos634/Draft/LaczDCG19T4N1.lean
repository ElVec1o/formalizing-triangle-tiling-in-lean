-- Draft/LaczDCG19T4N1.lean -- DCG 19 Thm 4, true-vertex form (step 1): (a) arg additivity along a segment: for q in [p,r] and z off [p,r],
--   arg((q-z)/(p-z)) + arg((r-z)/(q-z)) = arg((r-z)/(p-z)); (b) collinear + adjacent-edge condition => q in [p,r]; (c) orientation of a point on a chord.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear95

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4
open Erdos634.Draft.LaczFormal.WN (windP wind turnSum angStep edgeSetP edgeSet ratio_mem_slitPlane)

namespace Erdos634.Draft.LaczFormal4E

theorem arg_add_seg (p q r z : ℂ) (hq : q ∈ segment ℝ p r) (hz : z ∉ segment ℝ p r) :
    Complex.arg ((q - z) / (p - z)) + Complex.arg ((r - z) / (q - z)) = Complex.arg ((r - z) / (p - z)) := by
  have hq' := hq
  obtain ⟨a, b, ha, hb, hab, hqe⟩ := hq'
  have hzp : z ∉ segment ℝ p q := fun h => hz ((convex_segment p r).segment_subset (left_mem_segment ℝ _ _) hq h)
  have hpz : p - z ≠ 0 := fun h => hz (by rw [← sub_eq_zero.1 h]; exact left_mem_segment ℝ _ _)
  have hqz : q - z ≠ 0 := fun h => hz (by rw [← sub_eq_zero.1 h]; exact hq)
  have hu := ratio_mem_slitPlane hz
  have hw := ratio_mem_slitPlane hzp
  set u := (r - z) / (p - z) with hudef
  set w := (q - z) / (p - z) with hwdef
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hw
  have hu0 : u ≠ 0 := Complex.slitPlane_ne_zero hu
  have hq2 : q = (a : ℂ) * p + (b : ℂ) * r := by rw [← hqe]; simp [Complex.real_smul]
  have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
  have hwe : w = (a : ℂ) + (b : ℂ) * u := by
    have h2 : q - z = (a : ℂ) * (p - z) + (b : ℂ) * (r - z) := by rw [hq2]; linear_combination z * hab'
    rw [hwdef, hudef, h2]
    field_simp
  have himw : w.im = b * u.im := by
    rw [hwe]; simp
  have hrat : (r - z) / (q - z) = u * w⁻¹ := by
    rw [hudef, hwdef]; field_simp
  have hargw := (Complex.mem_slitPlane_iff_arg.mp hw).1
  have hargu := (Complex.mem_slitPlane_iff_arg.mp hu).1
  have hwi : Complex.arg w⁻¹ = - Complex.arg w := by rw [Complex.arg_inv, if_neg hargw]
  have hrange : Complex.arg u + Complex.arg w⁻¹ ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [hwi]
    have h1 := Complex.neg_pi_lt_arg u
    have h2 := Complex.arg_le_pi u
    have h3 := Complex.neg_pi_lt_arg w
    have h4 := Complex.arg_le_pi w
    have h2' : Complex.arg u < Real.pi := lt_of_le_of_ne h2 hargu
    have h4' : Complex.arg w < Real.pi := lt_of_le_of_ne h4 hargw
    rcases le_or_gt 0 u.im with hi | hi
    · have e1 : 0 ≤ Complex.arg u := Complex.arg_nonneg_iff.mpr hi
      have e2 : 0 ≤ Complex.arg w := Complex.arg_nonneg_iff.mpr (by rw [himw]; positivity)
      constructor <;> linarith
    · have e1 : Complex.arg u < 0 := Complex.arg_neg_iff.mpr hi
      have e2 : Complex.arg w ≤ 0 := by
        have hwi0 : w.im ≤ 0 := by rw [himw]; nlinarith
        rcases lt_or_eq_of_le hwi0 with h | h
        · exact (Complex.arg_neg_iff.mpr h).le
        · have hre : 0 < w.re := by
            rcases hw with h' | h'
            · exact h'
            · exact absurd h h'
          exact (Complex.arg_eq_zero_iff.mpr ⟨hre.le, h⟩).le
      constructor <;> linarith
  rw [hrat, Complex.arg_mul hu0 (inv_ne_zero hw0) hrange, hwi]
  ring

end Erdos634.Draft.LaczFormal4E
