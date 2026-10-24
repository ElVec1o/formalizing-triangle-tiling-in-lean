-- Draft/LaczFormalIIcGenWitL.lean -- IIc GENERIC witness, step L: `alpha/pi` is IRRATIONAL for the 204-tile octagon witness (`genDiss`, gamma = pi/4), so the witness satisfies `AngGen` AND the irrationality
-- that `AngGen` itself does not state.  Proof: with c = cos alpha, `4 s c = 8 - 2 sqrt2`, `s^2 = 5 - 2 sqrt2`, hence `x = 2 cos(2 alpha) = (24 - 4 sqrt2)/17`.  If alpha = q pi then x is an algebraic integer
-- (Mathlib `Real.isIntegral_two_mul_cos_rat_mul_pi`), so is its Galois conjugate x' = (24 + 4 sqrt2)/17 (`Row2.poly_conj`), so x + x' = 48/17 would be an integer.  NOTE, UNAUDITED.
-- Credit: Laczkovich (DCG 48 (2012)), Beeson, Beeson-Zhang, Niven-type integrality (Mathlib).
import Erdos634.Draft.LaczFormalIIcGenWitJ
import Erdos634.Draft.FluxERow2Q

namespace Erdos634.Draft.LaczFormal.GenWit

open Erdos634.Geometry Erdos634.CertCoord Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal.RG Erdos634.Draft.LaczFormal.Graph Z2

theorem genDiss_cos2alpha : 17 * (2 * Real.cos (2 * genDiss.model.angleAt 0)) = 24 - 4 * Real.sqrt 2 := by
  obtain ⟨e0, -, -⟩ := cos_laws_model
  rw [slen0_eq, slen1_eq] at e0
  have hcc := slen2_sq
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  set c := Real.cos (genDiss.model.angleAt 0) with hc
  set s := RG.slen genDiss 2 with hs
  set r := Real.sqrt 2 with hr
  have h1 : 4 * s * c = 8 - 2 * r := by nlinarith
  have h2 : 16 * (5 - 2 * r) * c ^ 2 = (8 - 2 * r) ^ 2 := by
    rw [← hcc, ← h1]; ring
  have h3 : 34 * c ^ 2 = 29 - 2 * r := by
    have h4 : (5 + 2 * r) * (16 * (5 - 2 * r) * c ^ 2) = (5 + 2 * r) * (8 - 2 * r) ^ 2 := by rw [h2]
    nlinarith
  rw [Real.cos_two_mul]
  nlinarith

/-- **alpha/pi is irrational for the generic IIc witness.** -/
theorem alpha_irrational_GenWit : ¬ ∃ q : ℚ, genDiss.model.angleAt 0 = (q : ℝ) * Real.pi := by
  rintro ⟨q, hq⟩
  have hs : Real.sqrt 2 ^ 2 = ((2 : ℚ) : ℝ) := by push_cast; exact Real.sq_sqrt (by norm_num)
  have hirr : ∀ t : ℚ, Real.sqrt 2 ≠ t := by
    intro t ht
    have : Irrational (Real.sqrt 2) := irrational_sqrt_two
    exact this ⟨t, ht.symm⟩
  have hc := genDiss_cos2alpha
  set x : ℝ := 2 * Real.cos (2 * genDiss.model.angleAt 0) with hx
  have hxint : IsIntegral ℤ x := by
    have : x = 2 * Real.cos (((2 * q : ℚ) : ℝ) * Real.pi) := by rw [hx, hq]; push_cast; ring_nf
    rw [this]; exact Real.isIntegral_two_mul_cos_rat_mul_pi _
  have hxab : x = ((24 / 17 : ℚ) : ℝ) + ((-4 / 17 : ℚ) : ℝ) * Real.sqrt 2 := by push_cast; linarith
  set x' : ℝ := ((24 / 17 : ℚ) : ℝ) - ((-4 / 17 : ℚ) : ℝ) * Real.sqrt 2 with hx'
  have hx'int : IsIntegral ℤ x' := by
    obtain ⟨P, hPm, hP⟩ := hxint
    obtain ⟨A, B, h1, h2⟩ := Row2.poly_conj hs (24 / 17) (-4 / 17) P
    rw [hxab, h1] at hP
    have hB : B = 0 := by
      by_contra hB0
      apply hirr (-A / B)
      have hBr : (B : ℝ) ≠ 0 := by exact_mod_cast hB0
      push_cast; field_simp; linarith
    have hA : (A : ℝ) = 0 := by rw [hB] at hP; simpa using hP
    exact ⟨P, hPm, by rw [hx', h2, hA, hB]; simp⟩
  obtain ⟨U, hU⟩ := (hxint.add hx'int).exists_int_iff_exists_rat.mp
    ⟨48 / 17, by rw [hxab, hx']; push_cast; ring⟩
  have e1 : (U : ℝ) = 48 / 17 := by rw [← hU, hxab, hx']; push_cast; ring
  have e2 : (17 * U : ℝ) = 48 := by rw [e1]; ring
  have e3 : (17 * U : ℤ) = 48 := by exact_mod_cast e2
  omega

/-- The second unknown angle `beta = 3pi/4 - alpha` is irrational too. -/
theorem beta_irrational_GenWit : ¬ ∃ q : ℚ, genDiss.model.angleAt 1 = (q : ℝ) * Real.pi := by
  rintro ⟨q, hq⟩
  apply alpha_irrational_GenWit
  have hs := angleAt_sum genDiss.model
  have h2 := angle2_eq
  refine ⟨3 / 4 - q, ?_⟩
  push_cast
  rw [show genDiss.model.angleAt 0 = Real.pi - genDiss.model.angleAt 1 - genDiss.model.angleAt 2 by linarith, hq, h2]
  ring

/-- The witness satisfies the generic-angle hypothesis `AngGen` together with irrationality of alpha/pi and beta/pi (gamma = pi/4). -/
theorem genDiss_angGen_irr : AngGen (fun l => genDiss.model.angleAt l) ∧
    (¬ ∃ q : ℚ, genDiss.model.angleAt 0 = (q : ℝ) * Real.pi) ∧ (¬ ∃ q : ℚ, genDiss.model.angleAt 1 = (q : ℝ) * Real.pi) ∧
    genDiss.model.angleAt 2 = Real.pi / 4 :=
  ⟨genDiss_angGen, alpha_irrational_GenWit, beta_irrational_GenWit, angle2_eq⟩

end Erdos634.Draft.LaczFormal.GenWit

#print axioms Erdos634.Draft.LaczFormal.GenWit.alpha_irrational_GenWit
#print axioms Erdos634.Draft.LaczFormal.GenWit.genDiss_angGen_irr
