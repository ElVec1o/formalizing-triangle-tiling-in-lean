import Mathlib
import Erdos634.Draft.LaczWrap2Thm26
import Erdos634.Draft.LaczWrapDMIntro

/-!
# Wk22CSix: DM 140 (1995), Introduction claims (ii) and "`c(T) <= s(T)`": `c(T) = 6` for infinitely many isosceles triangles (2026-11-22)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.
Credit: Laczkovich (Discrete Math. 140 (1995), Introduction (ii), Theorems 2.6 and 4.2), Beeson-Zhang; Niven's theorem is Mathlib's.
Rows: DM-Intro-a (ii) and `c <= s`; DM-Thm2.6 ("`= 6`" form of the introduction).  Statement-match read still owed (no label moved).

The earlier leaves give `6 <= (cSet T).encard` (`LaczWrap2Thm26.thm26_c_ge_six_wide`, the print's `>= 6`) and `sT T <= 6` for a triangle whose
angles are not all rational multiples of pi (`T42A.thm42`).  Missing for the introduction's "`c(T) = 6`": (1) `c <= s` as a lemma, (2) an irrational
angle for the triangles of the family, (3) the combination, with `Finite` carried (the Lean `ncard` of an infinite set is `0`).
* `cSet_subset_sSet`: `cSet T subset sSet T` (a congruent dissection is a similar-pieces dissection: `CongruentDissection.toRegion`, `toSimRD`).
* `cT_le_sT`: `(sSet T).Finite -> (cSet T).Finite and cT T <= sT T`.
* `angles_not_rational`: for rational `r in (2, 51/25)`, every triangle with angles `(alphaOf r, alphaOf r, pi - 2 alphaOf r)` has an angle that is not
  a rational multiple of pi: `sin (alphaOf r / 6) = sQ r` is rational and lies in `(1/7, 1/6)`, which contains none of Niven's values `0, +-1/2, +-1`.
  (This replaces Conway-Jones for this purpose.)
* `thm26_c_eq_six`: the set of base angles `alpha in (pi/12, pi/3)` that have an isosceles triangle `T` with angles `(alpha, alpha, pi - 2 alpha)`,
  `(cSet T).Finite` and `cT T = 6`, is infinite.
Witness for the hypotheses of `cT_le_sT`: `cT_le_sT_witness` (the triangle of `T42A.thm42_witness`, sSet finite).  The conclusion of `thm26_c_eq_six` is an infinite set,
so it is non-empty by itself.
NOT done (named): the "every admissible r" form of Theorem 2.6 (needs `Bad subset Q pi`), and the upper range `alpha >= pi/3` of the print.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.LaczL35 Erdos634.Laczkovich9 Erdos634.Laczkovich9x

namespace Erdos634.Draft.Wk22CSix

open Erdos634.Draft.LaczFormal.T51i14 (sSet sT)

/-- `c(T)`'s classes are among `s(T)`'s: a dissection into congruent copies is a dissection into similar copies. -/
theorem cSet_subset_sSet (T : Tri) : cSet T ⊆ sSet T := by
  rintro m ⟨N, D, hD, rfl⟩
  refine ⟨N, Erdos634.Draft.LaczFormal4.toSimRD D.toRegion, ?_, rfl⟩
  show D.target.carrier = T.carrier
  rw [hD]

/-- **`c(T) <= s(T)`** (the print's "obviously"), with the finiteness carried. -/
theorem cT_le_sT (T : Tri) (h : (sSet T).Finite) : (cSet T).Finite ∧ cT T ≤ sT T :=
  ⟨h.subset (cSet_subset_sSet T), Set.ncard_le_ncard (cSet_subset_sSet T) h⟩

/-- hypotheses of `cT_le_sT` are satisfiable: the triangle of `T42A.thm42_witness`. -/
theorem cT_le_sT_witness : ∃ T : Tri, (sSet T).Finite ∧ (cSet T).Finite ∧ cT T ≤ sT T ∧ sT T ≤ 6 := by
  obtain ⟨T, -, hf, h6⟩ := Erdos634.Draft.LaczFormal.T42A.thm42_witness
  exact ⟨T, hf, (cT_le_sT T hf).1, (cT_le_sT T hf).2, h6⟩

/-- for `r` rational in `(2, 51/25)`, the base angle `alphaOf r` is not a rational multiple of pi (Niven). -/
theorem alphaOf_not_rat (r : ℚ) (h1 : 2 < r) (h2 : r < 51 / 25) : ¬ ∃ q : ℚ, alphaOf r = q * Real.pi := by
  rintro ⟨q, hq⟩
  obtain ⟨a, b⟩ := Erdos634.Draft.LaczWrap2Thm26.sQ_mid r h1 h2
  have hr3 : 3 < r ^ 2 := by nlinarith
  have hs1 : ((sQ r : ℚ) : ℝ) < 1 := by exact_mod_cast Erdos634.Draft.LaczWrap2Thm26.sQ_lt_one' hr3
  have hs0 : (0 : ℝ) < ((sQ r : ℚ) : ℝ) := by exact_mod_cast Erdos634.Draft.LaczWrap2Thm26.sQ_pos' hr3
  have hsin : Real.sin (Real.arcsin ((sQ r : ℚ) : ℝ)) = ((sQ r : ℚ) : ℝ) :=
    Real.sin_arcsin (by linarith) (by linarith)
  have hx : Real.arcsin ((sQ r : ℚ) : ℝ) = ((q / 6 : ℚ) : ℝ) * Real.pi := by
    unfold alphaOf at hq
    push_cast
    linarith
  have hn := _root_.niven_sin (θ := Real.arcsin ((sQ r : ℚ) : ℝ)) ⟨q / 6, hx⟩ ⟨sQ r, hsin⟩
  rw [hsin] at hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with h | h | h | h | h <;> linarith

/-- every isosceles triangle with base angle `alphaOf r` (r in (2, 51/25)) has an angle that is not a rational multiple of pi. -/
theorem angles_not_rational (r : ℚ) (h1 : 2 < r) (h2 : r < 51 / 25) (T : Tri)
    (hT : HasAngles T (alphaOf r) (alphaOf r) (Real.pi - 2 * alphaOf r)) :
    ¬ ∀ k, ∃ q : ℚ, T.angleAt k = q * Real.pi := by
  intro hall
  obtain ⟨σ, h0, -, -⟩ := hT
  obtain ⟨q, hq⟩ := hall (σ 0)
  exact alphaOf_not_rat r h1 h2 ⟨q, h0.symm.trans hq⟩

/-- **DM 140, Introduction (ii) as a Lean theorem: `c(T) = 6` for infinitely many isosceles triangles `T`** (one `alpha` per admissible rational `r`
in `(2, 51/25)`, the finitely many `Bad` values removed); `cSet T` is finite and `cT T = 6`. -/
theorem thm26_c_eq_six :
    {α : ℝ | Real.pi / 12 < α ∧ α < Real.pi / 3 ∧
      ∃ T : Tri, HasAngles T α α (Real.pi - 2 * α) ∧ (cSet T).Finite ∧ cT T = 6}.Infinite := by
  have hinj : Set.InjOn alphaOf (Set.Ioo (2 : ℚ) (51 / 25)) := by
    refine Erdos634.Draft.LaczWrap2Thm26.alphaOf_inj_pos.mono ?_
    rintro r ⟨h1, h2⟩
    exact ⟨by linarith, by nlinarith⟩
  have hinf : (alphaOf '' Set.Ioo (2 : ℚ) (51 / 25)).Infinite :=
    Set.Infinite.image hinj (Set.Ioo_infinite (by norm_num))
  refine (hinf.diff Erdos634.Draft.LaczWrap2Thm26.bad_finite).mono ?_
  rintro α ⟨⟨r, ⟨h1, h2⟩, rfl⟩, hb⟩
  have hr0 : 0 < r := by linarith
  have hr3 : 3 < r ^ 2 := by nlinarith
  obtain ⟨-, b⟩ := Erdos634.Draft.LaczWrap2Thm26.sQ_mid r h1 h2
  have hs : ((sQ r : ℚ) : ℝ) < Real.sin (Real.pi / 18) :=
    lt_trans b Erdos634.Draft.LaczWrap2Thm26.sin_pi18_gt
  rcases Erdos634.Draft.LaczWrap2Thm26.thm26_family_wide r hr0 hr3 hs with h | ⟨-, h13, ⟨T, hT⟩, hall⟩
  · exact absurd h hb
  · refine ⟨Erdos634.Draft.LaczWrap2Thm26.alphaOf_gt r h1 h2, h13, T, hT, ?_⟩
    have hge : (6 : ℕ∞) ≤ (cSet T).encard :=
      Erdos634.Draft.LaczWrapThm26.sixShapes_encard T (hall T hT)
    obtain ⟨hf, h6⟩ := Erdos634.Draft.LaczFormal.T42A.thm42 T (angles_not_rational r h1 h2 T hT)
    obtain ⟨hcf, hle⟩ := cT_le_sT T hf
    refine ⟨hcf, ?_⟩
    have e : ((cSet T).ncard : ℕ∞) = (cSet T).encard := hcf.cast_ncard_eq
    have h6' : 6 ≤ (cSet T).ncard := by
      rw [← e] at hge
      exact_mod_cast hge
    have e2 : cT T = (cSet T).ncard := rfl
    omega

end Erdos634.Draft.Wk22CSix

#print axioms Erdos634.Draft.Wk22CSix.cSet_subset_sSet
#print axioms Erdos634.Draft.Wk22CSix.cT_le_sT
#print axioms Erdos634.Draft.Wk22CSix.cT_le_sT_witness
#print axioms Erdos634.Draft.Wk22CSix.alphaOf_not_rat
#print axioms Erdos634.Draft.Wk22CSix.angles_not_rational
#print axioms Erdos634.Draft.Wk22CSix.thm26_c_eq_six
