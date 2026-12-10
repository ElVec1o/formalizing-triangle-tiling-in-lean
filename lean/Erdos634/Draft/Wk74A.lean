import Mathlib
import Erdos634.Draft.Wk22CSix

/-!
# Wk74A: Laczkovich, Discrete Math. 140 (1995), Theorem 2.6 for EVERY admissible `r` (2026-11-28)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.
Credit: M. Laczkovich (Discrete Math. 140 (1995) 79-94, Theorem 2.6).  Niven's theorem is Mathlib's.

Printed proof: "Let r be a rational number such that r > sqrt 3 and (r^2-3)/(r^2+3) < sin(pi/18), and let 0 < alpha < pi/3 be
defined by sin(alpha/6) = (r^2-3)/(r^2+3). Then sin(alpha/6) and sqrt 3 cos(alpha/6) are both rational. Let T denote the triangle of
angles alpha, alpha, pi - 2 alpha; we prove that c(T) >= 6 ... Since sin(alpha/6) is rational and 0 < alpha/6 < pi/6, alpha is not a
rational multiple of pi (Niven). Therefore the triples listed in (3) are different."
The earlier leaf `LaczWrap2Thm26` excluded a finite exceptional set `Bad` and named "Bad has no alphaOf r" as needing Conway-Jones.
It does not: `alpha / 6` has a rational sine, so Niven's theorem gives that `alpha` is not in `Q pi`, and two of the six triples can only
coincide at an `alpha` in `Q pi`.  This is the printed argument.
* `alphaOf_not_rat_adm` (Niven), `bad_rat` (`Bad` lies in `Q pi`), `not_bad_adm`.
* `thm26_every_admissible`: the printed proof's statement for every admissible `r`, with `c(T) >= 6` and, through Theorem 4.2, `c(T) = 6`.
* `thm26_infinite`: the printed Theorem 2.6 (infinitely many isosceles triangles with `c(T) >= 6`), from the whole admissible family.
Witness: `adm_witness` (`r = 351/200` is admissible).  Controls: `not_adm_one` (`r = 1` is not admissible),
`bad_nonempty` (`Bad` is not empty, so `not_bad_adm` is not a triviality).
-/

open scoped Classical
open Erdos634.Geometry Erdos634.LaczL35 Erdos634.Laczkovich9 Erdos634.Laczkovich9x
open Erdos634.Laczkovich9v Erdos634.Laczkovich9w
open Erdos634.Draft.LaczWrap2Thm26
open Erdos634.Draft.LaczFormal.T51i14 (sSet sT)

namespace Erdos634.Draft.Wk74

/-- the printed hypotheses on `r`: `r > sqrt 3` and `(r^2-3)/(r^2+3) < sin(pi/18)`. -/
def Adm (r : ℚ) : Prop := Real.sqrt 3 < (r : ℝ) ∧ ((sQ r : ℚ) : ℝ) < Real.sin (Real.pi / 18)

theorem adm_pos {r : ℚ} (h : Adm r) : 0 < r ∧ 3 < r ^ 2 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h0 : (0 : ℝ) < r := lt_trans hs h.1
  have h2 : (3 : ℝ) < (r : ℝ) ^ 2 := by nlinarith [h.1]
  exact ⟨by exact_mod_cast h0, by exact_mod_cast h2⟩

theorem sin_pi18_lt_half : Real.sin (Real.pi / 18) < 1 / 2 := by
  have h2 := Real.pi_lt_d2
  have h := Real.sin_le (x := Real.pi / 18) (by positivity)
  linarith

/-- **Niven step of the printed proof:** for an admissible `r`, `alphaOf r` is not a rational multiple of `pi`. -/
theorem alphaOf_not_rat_adm {r : ℚ} (h : Adm r) : ¬ ∃ q : ℚ, alphaOf r = q * Real.pi := by
  rintro ⟨q, hq⟩
  obtain ⟨-, h3⟩ := adm_pos h
  have hs1 : ((sQ r : ℚ) : ℝ) < 1 := by exact_mod_cast sQ_lt_one' h3
  have hs0 : (0 : ℝ) < ((sQ r : ℚ) : ℝ) := by exact_mod_cast sQ_pos' h3
  have hsin : Real.sin (Real.arcsin ((sQ r : ℚ) : ℝ)) = ((sQ r : ℚ) : ℝ) :=
    Real.sin_arcsin (by linarith) (by linarith)
  have hx : Real.arcsin ((sQ r : ℚ) : ℝ) = ((q / 6 : ℚ) : ℝ) * Real.pi := by
    unfold alphaOf at hq
    push_cast
    linarith
  have hn := _root_.niven_sin (θ := Real.arcsin ((sQ r : ℚ) : ℝ)) ⟨q / 6, hx⟩ ⟨sQ r, hsin⟩
  rw [hsin] at hn
  have hh := lt_trans h.2 sin_pi18_lt_half
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with e | e | e | e | e <;> linarith

/-- the `alpha`-coefficients of the six printed triples (3). -/
def cA : Fin 6 → Fin 3 → ℚ :=
  ![![1, 1, -2], ![1, -1, 0], ![1, 2, -3], ![1, -3/2, 1/2], ![-2/3, 1, -1/3], ![1, -1, 0]]
/-- the `pi`-coefficients of the six printed triples (3). -/
def cB : Fin 6 → Fin 3 → ℚ :=
  ![![0, 0, 1], ![0, 1/2, 1/2], ![0, 0, 1], ![0, 1/2, 1/2], ![1/3, 0, 2/3], ![0, 1/3, 2/3]]

theorem six_affine (α : ℝ) (j : Fin 6) (m : Fin 3) :
    (![sixX α j, sixY α j, sixZ α j] : Fin 3 → ℝ) m = (cA j m : ℝ) * α + (cB j m : ℝ) * Real.pi := by
  fin_cases j <;> fin_cases m <;> simp [sixX, sixY, sixZ, cA, cB] <;> ring

/-- **two of the six triples can coincide only at a rational multiple of pi.** -/
theorem bad_rat (α : ℝ) (h : α ∈ Bad) : ∃ q : ℚ, α = q * Real.pi := by
  by_contra hirr
  obtain ⟨i, j, hij, σ, hE⟩ := h
  have hpi := Real.pi_pos
  have coef : ∀ k, cA j (σ k) = cA i k ∧ cB j (σ k) = cB i k := by
    intro k
    have e := hE k
    rw [six_affine α j (σ k), six_affine α i k] at e
    have e' : ((cA j (σ k) - cA i k : ℚ) : ℝ) * α = ((cB i k - cB j (σ k) : ℚ) : ℝ) * Real.pi := by
      push_cast; linear_combination e
    have hA : cA j (σ k) - cA i k = 0 := by
      by_contra hne
      apply hirr
      refine ⟨(cB i k - cB j (σ k)) / (cA j (σ k) - cA i k), ?_⟩
      have hne' : ((cA j (σ k) - cA i k : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hne
      rw [Rat.cast_div, div_mul_eq_mul_div, eq_div_iff hne', mul_comm]
      exact e'
    rw [hA, Rat.cast_zero, zero_mul] at e'
    have hB : cB i k - cB j (σ k) = 0 := by
      have := (mul_eq_zero.mp e'.symm).resolve_right hpi.ne'
      exact_mod_cast this
    exact ⟨by linarith, by linarith⟩
  have hE' : E (α + 1) i j σ := by
    intro k
    rw [six_affine (α + 1) j (σ k), six_affine (α + 1) i k, (coef k).1, (coef k).2]
  have := E_unique i j hij σ α (α + 1) hE hE'
  linarith

theorem not_bad_adm {r : ℚ} (h : Adm r) : alphaOf r ∉ Bad :=
  fun hb => alphaOf_not_rat_adm h (bad_rat _ hb)

/-- the angles of the printed isosceles triangle are not all rational multiples of `pi`. -/
theorem angles_not_rational_adm {r : ℚ} (h : Adm r) (T : Tri)
    (hT : HasAngles T (alphaOf r) (alphaOf r) (Real.pi - 2 * alphaOf r)) :
    ¬ ∀ k, ∃ q : ℚ, T.angleAt k = q * Real.pi := by
  intro hall
  obtain ⟨σ, h0, -, -⟩ := hT
  obtain ⟨q, hq⟩ := hall (σ 0)
  exact alphaOf_not_rat_adm h ⟨q, h0.symm.trans hq⟩

/-- **Laczkovich, DM 140, Theorem 2.6, as proved in print, for EVERY admissible `r`.**  `0 < alpha < pi/3`, `sin(alpha/6)` is the printed
rational, `sqrt 3 cos(alpha/6)` is rational, `alpha` is not a rational multiple of pi, the isosceles triangle exists, and every triangle `T`
with angles `(alpha, alpha, pi - 2 alpha)` is dissected into congruent triangles of each of six pairwise non-similar shapes
(`SixShapes`), so `6 <= c(T)`; in fact `c(T) = 6` (with `s(T) <= 6`, Theorem 4.2). -/
theorem thm26_every_admissible (r : ℚ) (h : Adm r) :
    0 < alphaOf r ∧ alphaOf r < Real.pi / 3 ∧
    Real.sin (alphaOf r / 6) = (sQ r : ℚ) ∧ Real.sqrt 3 * Real.cos (alphaOf r / 6) = (uQ r : ℚ) ∧
    (¬ ∃ q : ℚ, alphaOf r = q * Real.pi) ∧
    (∃ T : Tri, HasAngles T (alphaOf r) (alphaOf r) (Real.pi - 2 * alphaOf r)) ∧
    ∀ T : Tri, HasAngles T (alphaOf r) (alphaOf r) (Real.pi - 2 * alphaOf r) →
      SixShapes T ∧ (6 : ℕ∞) ≤ (cSet T).encard ∧ (cSet T).Finite ∧ cT T = 6 := by
  obtain ⟨h0, h3⟩ := adm_pos h
  obtain ⟨-, -, hsin, hu⟩ := x_facts_wide h0 h3 h.2
  have e6 : alphaOf r / 6 = Real.arcsin ((sQ r : ℚ) : ℝ) := by unfold alphaOf; ring
  rcases thm26_family_wide r h0 h3 h.2 with hb | ⟨a0, a1, hex, hall⟩
  · exact absurd hb (not_bad_adm h)
  refine ⟨a0, a1, by rw [e6]; exact hsin, by rw [e6]; exact hu, alphaOf_not_rat_adm h, hex, fun T hT => ?_⟩
  have h6 := hall T hT
  have hge : (6 : ℕ∞) ≤ (cSet T).encard := Erdos634.Draft.LaczWrapThm26.sixShapes_encard T h6
  obtain ⟨hf, hs6⟩ := Erdos634.Draft.LaczFormal.T42A.thm42 T (angles_not_rational_adm h T hT)
  obtain ⟨hcf, hle⟩ := Erdos634.Draft.Wk22CSix.cT_le_sT T hf
  refine ⟨h6, hge, hcf, ?_⟩
  have e : ((cSet T).ncard : ℕ∞) = (cSet T).encard := hcf.cast_ncard_eq
  have h6' : 6 ≤ (cSet T).ncard := by
    rw [← e] at hge
    exact_mod_cast hge
  have e2 : cT T = (cSet T).ncard := rfl
  omega

/-- `r = 351/200` is admissible (witness for the hypotheses). -/
theorem adm_witness : Adm (351 / 200) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  refine ⟨?_, lt_trans ?_ sin_pi18_gt⟩
  · push_cast; nlinarith
  · have : sQ (351 / 200) < 1 / 6 := by unfold sQ; norm_num
    have c : ((sQ (351 / 200) : ℚ) : ℝ) < (((1 : ℚ) / 6 : ℚ) : ℝ) := by exact_mod_cast this
    push_cast at c ⊢; exact c

/-- every rational in `(2, 51/25)` is admissible. -/
theorem adm_of_mem {r : ℚ} (h1 : 2 < r) (h2 : r < 51 / 25) : Adm r := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have hr : (2 : ℝ) < r := by exact_mod_cast h1
  refine ⟨by nlinarith, lt_trans (sQ_mid r h1 h2).2 sin_pi18_gt⟩

theorem adm_infinite : {r : ℚ | Adm r}.Infinite :=
  (Set.Ioo_infinite (show (2 : ℚ) < 51 / 25 by norm_num)).mono (fun _ h => adm_of_mem h.1 h.2)

/-- **Laczkovich, DM 140, Theorem 2.6 as printed: there are infinitely many isosceles triangles with `c(T) >= 6`.**  The set of base angles
`alphaOf r`, `r` admissible (the WHOLE printed family), is infinite, and for each of them an isosceles triangle with that base angle exists
and has `c(T) >= 6` (here also `c(T) = 6`).  Distinct base angles in `(0, pi/3)` give non-similar triangles. -/
theorem thm26_infinite :
    (alphaOf '' {r : ℚ | Adm r}).Infinite ∧
    ∀ α ∈ alphaOf '' {r : ℚ | Adm r}, 0 < α ∧ α < Real.pi / 3 ∧
      ∃ T : Tri, HasAngles T α α (Real.pi - 2 * α) ∧ (6 : ℕ∞) ≤ (cSet T).encard ∧ (cSet T).Finite ∧ cT T = 6 := by
  constructor
  · refine Set.Infinite.image ?_ adm_infinite
    refine alphaOf_inj_pos.mono ?_
    intro r hr
    exact adm_pos hr
  · rintro α ⟨r, hr, rfl⟩
    obtain ⟨a0, a1, -, -, -, ⟨T, hT⟩, hall⟩ := thm26_every_admissible r hr
    obtain ⟨-, b, c, d⟩ := hall T hT
    exact ⟨a0, a1, T, hT, b, c, d⟩

/-- negative control for `not_bad_adm`: `Bad` is not empty (at `alpha = pi/4` the first two printed triples coincide), so excluding it needs
the admissibility of `r`. -/
theorem bad_nonempty : Real.pi / 4 ∈ Bad := by
  refine ⟨0, 1, by decide, Equiv.refl _, fun k => ?_⟩
  fin_cases k <;> simp [sixX, sixY, sixZ] <;> ring

/-- negative control for `Adm`: `r = 1` is not admissible (`r > sqrt 3` fails). -/
theorem not_adm_one : ¬ Adm 1 := by
  intro h
  have := (adm_pos h).2
  norm_num at this

end Erdos634.Draft.Wk74

#print axioms Erdos634.Draft.Wk74.alphaOf_not_rat_adm
#print axioms Erdos634.Draft.Wk74.bad_rat
#print axioms Erdos634.Draft.Wk74.thm26_every_admissible
#print axioms Erdos634.Draft.Wk74.adm_witness
#print axioms Erdos634.Draft.Wk74.thm26_infinite
#print axioms Erdos634.Draft.Wk74.bad_nonempty
#print axioms Erdos634.Draft.Wk74.not_adm_one
