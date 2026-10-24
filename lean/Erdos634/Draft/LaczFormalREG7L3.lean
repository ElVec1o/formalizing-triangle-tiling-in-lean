import Mathlib.NumberTheory.Real.Irrational
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Beeson TT-I (arXiv 1206.2231) Lemma 3, sub-claim: `tan θ` rational and `sin θ` irrational give degree 4 (internal working notes)

NOTE, UNAUDITED.  Credit: Beeson (arXiv 1206.2231), Beeson-Rosu, Zhang, Laczkovich.  Formalization debt, not /goal progress.

`zeta_degree_four`: `ζ = e^{iθ}`, `tan θ = t ∈ Q`, `sin θ ∉ Q`, `cos θ ≠ 0` (so tan is defined) imply `deg_Q ζ = 4`.
Proof: `ζ` is a root of `X^4 + (2 - 4u) X^2 + 1` with `u = cos² θ = 1/(1+t²) ∈ Q`, so the degree is at most 4.  `Q(ζ)` contains `sin θ` (degree 2 over Q), so
2 divides the degree; and `ζ ∉ Q(sin θ) ⊂ R`, so the degree is not 2.
-/

open Real Polynomial

namespace Erdos634.Draft.LaczFormal.REG7L3

theorem zeta_degree_four (θ : ℝ) (t : ℚ) (hc : Real.cos θ ≠ 0) (ht : Real.tan θ = t)
    (hs : ¬ ∃ q : ℚ, Real.sin θ = q) :
    (minpoly ℚ (Complex.exp (θ * Complex.I))).natDegree = 4 := by
  set c := Real.cos θ with hcdef
  set s := Real.sin θ with hsdef
  have hst : s = t * c := by
    have := ht; rw [Real.tan_eq_sin_div_cos] at this
    rw [div_eq_iff hc] at this; linarith
  have hcs : c ^ 2 + s ^ 2 = 1 := by rw [hcdef, hsdef]; exact Real.cos_sq_add_sin_sq θ
  have hc2 : c ^ 2 * (1 + (t : ℝ) ^ 2) = 1 := by
    have : s ^ 2 = (t : ℝ) ^ 2 * c ^ 2 := by rw [hst]; ring
    linear_combination hcs - this
  set u : ℚ := 1 / (1 + t ^ 2) with hu
  have hu' : (u : ℝ) = c ^ 2 := by
    rw [hu]; push_cast; rw [div_eq_iff (by positivity)]; linarith
  set ζ : ℂ := Complex.exp (θ * Complex.I) with hζ
  have hζ' : ζ = (c : ℂ) + (s : ℂ) * Complex.I := by
    rw [hζ, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hcsC : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  have hquad : ζ ^ 2 + 1 = 2 * c * ζ := by
    rw [hζ']; linear_combination (-1 : ℂ) * hcsC + (s : ℂ) ^ 2 * Complex.I_sq
  have hinv : ζ⁻¹ = (c : ℂ) - (s : ℂ) * Complex.I := by
    have hne : ζ ≠ 0 := Complex.exp_ne_zero _
    rw [inv_eq_of_mul_eq_one_right]
    rw [hζ']; linear_combination hcsC + (-(s : ℂ) ^ 2) * Complex.I_sq
  -- upper bound
  have hroot : aeval ζ ((X ^ 4 + C (2 - 4 * u) * X ^ 2 + 1 : ℚ[X])) = 0 := by
    have hu'' : (algebraMap ℚ ℂ u) = (c : ℂ) ^ 2 := by
      rw [show algebraMap ℚ ℂ u = ((u : ℝ) : ℂ) by simp, hu']; push_cast; ring
    have e : aeval ζ (X ^ 4 + C (2 - 4 * u) * X ^ 2 + 1 : ℚ[X]) = ζ ^ 4 + (2 - 4 * algebraMap ℚ ℂ u) * ζ ^ 2 + 1 := by
      simp
    rw [e, hu'']
    linear_combination (ζ ^ 2 + 1 + 2 * c * ζ) * hquad
  have hmon : (X ^ 4 + C (2 - 4 * u) * X ^ 2 + 1 : ℚ[X]).Monic := by monicity!
  have hint : IsIntegral ℚ ζ := ⟨_, hmon, by rw [← Polynomial.aeval_def]; exact hroot⟩
  have hle : (minpoly ℚ ζ).natDegree ≤ 4 := by
    have h1 := minpoly.degree_le_of_ne_zero (A := ℚ) (x := ζ) hmon.ne_zero hroot
    have h2 : (X ^ 4 + C (2 - 4 * u) * X ^ 2 + 1 : ℚ[X]).degree ≤ 4 := by compute_degree
    exact natDegree_le_iff_degree_le.mpr (h1.trans h2)
  have hpos : 0 < (minpoly ℚ ζ).natDegree := minpoly.natDegree_pos hint
  -- the subfield Q(sin θ)
  have hsne : (s : ℂ) ∉ (algebraMap ℚ ℂ).range := by
    rintro ⟨q, hq⟩
    apply hs; refine ⟨q, ?_⟩
    have : ((q : ℝ) : ℂ) = (s : ℂ) := by rw [← hq]; simp
    exact_mod_cast this.symm
  set r : ℚ := t ^ 2 * u with hr
  have hsroot : aeval (s : ℂ) (X ^ 2 - C r : ℚ[X]) = 0 := by
    simp only [map_sub, map_pow, aeval_X, aeval_C]
    have hr' : (r : ℝ) = ((t : ℝ) * c) ^ 2 := by rw [hr]; push_cast; rw [hu']; ring
    have : (algebraMap ℚ ℂ r) = ((t * c : ℝ) : ℂ) ^ 2 := by
      rw [show algebraMap ℚ ℂ r = ((r : ℝ) : ℂ) by simp, hr']; push_cast; ring
    rw [this, ← hst]; ring
  have hsint : IsIntegral ℚ (s : ℂ) :=
    ⟨X ^ 2 - C r, (by monicity! : (X ^ 2 - C r : ℚ[X]).Monic), by rw [← Polynomial.aeval_def]; exact hsroot⟩
  have hs2 : (minpoly ℚ (s : ℂ)).natDegree = 2 := by
    have hm2 : (X ^ 2 - C r : ℚ[X]).Monic := by monicity!
    have h1 := minpoly.degree_le_of_ne_zero (A := ℚ) (x := (s : ℂ)) hm2.ne_zero hsroot
    have h2 : (X ^ 2 - C r : ℚ[X]).degree ≤ 2 := by compute_degree
    have h3 : (minpoly ℚ (s : ℂ)).natDegree ≤ 2 := natDegree_le_iff_degree_le.mpr (h1.trans h2)
    have h4 := (minpoly.two_le_natDegree_iff hsint).mpr hsne
    omega
  set K := IntermediateField.adjoin ℚ ({ζ} : Set ℂ) with hK
  set L := IntermediateField.adjoin ℚ ({(s : ℂ)} : Set ℂ) with hL
  have hKr : Module.finrank ℚ K = (minpoly ℚ ζ).natDegree := IntermediateField.adjoin.finrank hint
  have hLr : Module.finrank ℚ L = 2 := by
    rw [hL, IntermediateField.adjoin.finrank hsint, hs2]
  haveI : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hint
  have hζK : ζ ∈ K := IntermediateField.mem_adjoin_simple_self ℚ ζ
  have hsK : (s : ℂ) ∈ K := by
    have hinvK : ζ⁻¹ ∈ K := K.inv_mem hζK
    have h2c : (2 : ℂ) * c = ζ + ζ⁻¹ := by rw [hinv, hζ']; ring
    have hcK : (c : ℂ) ∈ K := by
      have h2 : ((2 : ℚ) : ℂ) ≠ 0 := by norm_num
      have hm : (ζ + ζ⁻¹) * ((2 : ℚ)⁻¹ : ℚ) ∈ K := K.mul_mem (K.add_mem hζK hinvK) (K.algebraMap_mem _)
      convert hm using 1
      rw [← h2c]; push_cast; ring
    have : (s : ℂ) = (t : ℂ) * c := by rw [hst]; push_cast; ring
    rw [this]; exact K.mul_mem (K.algebraMap_mem t) hcK
  have hLK : L ≤ K := (IntermediateField.adjoin_le_iff).mpr (by simpa using hsK)
  have hdvd : 2 ∣ (minpoly ℚ ζ).natDegree := by
    have := IntermediateField.finrank_dvd_of_le_right hLK
    rwa [hLr, hKr] at this
  have hne2 : (minpoly ℚ ζ).natDegree ≠ 2 := by
    intro h2
    have hEq : L = K := IntermediateField.eq_of_le_of_finrank_eq hLK (by rw [hLr, hKr, h2])
    -- elements of L are real
    let R : IntermediateField ℚ ℂ := Complex.ofRealHom.fieldRange.toIntermediateField
      (fun q => ⟨(q : ℝ), by simp⟩)
    have hLR : L ≤ R := (IntermediateField.adjoin_le_iff).mpr (by
      intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz; exact ⟨s, rfl⟩)
    have : ζ ∈ R := hLR (hEq ▸ hζK)
    obtain ⟨w, hw⟩ := this
    have him : ζ.im = 0 := by rw [← hw]; simp
    have : ζ.im = s := by rw [hζ']; simp
    apply hs; refine ⟨0, ?_⟩; simp; linarith
  omega

/-- Witness for the hypotheses: `θ = π/4` has `tan θ = 1`, `cos θ ≠ 0`, and `sin θ = √2/2` irrational (so the conclusion gives degree 4, matching `φ(8) = 4`). -/
theorem zeta_degree_four_witness :
    ∃ (θ : ℝ) (t : ℚ), Real.cos θ ≠ 0 ∧ Real.tan θ = t ∧ ¬ (∃ q : ℚ, Real.sin θ = q) := by
  refine ⟨π / 4, 1, by rw [Real.cos_pi_div_four]; positivity, by rw [Real.tan_pi_div_four]; simp, ?_⟩
  rintro ⟨q, hq⟩
  rw [Real.sin_pi_div_four] at hq
  have : _root_.Irrational (Real.sqrt 2 / 2) := irrational_sqrt_two.div_natCast (by norm_num)
  exact this ⟨q, by rw [← hq]⟩

end Erdos634.Draft.LaczFormal.REG7L3

#print axioms Erdos634.Draft.LaczFormal.REG7L3.zeta_degree_four
#print axioms Erdos634.Draft.LaczFormal.REG7L3.zeta_degree_four_witness
