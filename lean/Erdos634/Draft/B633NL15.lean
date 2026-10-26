import Mathlib
import Erdos634.Draft.B633NL8
import Erdos634.Draft.B633NC

/-!
# B633NL15: the tile COUNT of the second tiling of Example 6.1 as a theorem about EVERY dissection (audit gap R2)

NOTE, UNAUDITED.  Credit: Beeson-Laczkovich-Zhang (arXiv 2604.03609 v3, Example 6.1: "the numbers of tiles required are 3575 and 126720"), Laczkovich (DM 140, Thm 2.5), Beeson-Rosu, Bonfioli, Paliy, Herdt.
Formalization debt, not progress on the /goal outcomes.

Example 6.1: `T = (A61, B61, pi/3)` with `A61 = 2 alpha`, `cos alpha = 13/14`; second tile `S = (A61, pi/3 - A61, 2 pi/3)`, side proportion `39 : 16 : 49`.

What is PROVED here (for every real `CongruentDissection N`, not an existence statement):
* `count_core`: tile angles `(A61, pi/3 - A61, 2 pi/3)` at vertices `0,1,2` and target angles `(A61, B61, pi/3)` force `16 N = 55 q^2`, where `q` is the rational ratio target side / tile side (opposite the 120 / 60 degree angle).
* `ex61_second_count_126720`: `N = 126720  <->  target side = 192 * tile side`; i.e. 126720 is EXACTLY the count of the tiling of `T` with sides `192 (39, 55, 49)` by `(39, 16, 49)`.
* `ex61_second_count_form`: the count of ANY such dissection (angles in any order, any scale) is `55 k^2` for an integer `k` (`126720 = 55 * 48^2`, `k = 48`).
* `ex61_exist_second_count_form`: the second dissection of `B633NL7.ex61_exist1` (existence from Laczkovich's construction) has `N = 55 k^2`.

What is NOT proved (named blocker, see the REPORT): that a dissection with `k = 48` EXISTS.  `ex61_exist1` fixes no scale (Lemma 2.1 chooses `q`), and the paper gives no coordinates for Figure 11.
My reading of Lemma 2.2 (ii),(iii) with the minimal strip number does not give 126720 (the paper's own footnote 6 says a construction following Fig. 7 of [10] needs far more tiles); the printed count comes from an optimised figure that is not in the text.
-/

open Real Erdos634.Geometry Erdos634.Draft.B633NL5 Erdos634.Draft.B633NL7 Erdos634.Draft.B633NC
open Erdos634.Draft.BeesonOther633A Erdos634.Draft.BeesonOther633E Erdos634.Draft.BeesonOther633I Erdos634.Geometry.A1Field

namespace Erdos634.Draft.B633NL15

variable {N : ℕ}

/-- a natural number that is a squarefree `m` times a rational square is `m` times an integer square -/
theorem sqfree_count (m n : ℕ) (hm : Squarefree m) (r : ℚ) (h : (n : ℚ) = m * r ^ 2) :
    ∃ k : ℕ, n = m * k ^ 2 := by
  have hn : (r.num : ℚ) = r * r.den := (Rat.mul_den_eq_num r).symm
  have h1 : (n : ℚ) * (r.den : ℚ) ^ 2 = m * (r.num : ℚ) ^ 2 := by rw [hn, h]; ring
  have h2 : (n : ℤ) * (r.den : ℤ) ^ 2 = m * r.num ^ 2 := by exact_mod_cast h1
  have h3 : n * r.den ^ 2 = m * r.num.natAbs ^ 2 := by
    have := congrArg Int.natAbs h2
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  have hcop : Nat.Coprime (r.den ^ 2) (r.num.natAbs ^ 2) :=
    Nat.Coprime.pow 2 2 r.reduced.symm
  have hd : r.den ^ 2 ∣ m * r.num.natAbs ^ 2 := ⟨n, by rw [← h3]; ring⟩
  have hdm : r.den ^ 2 ∣ m := hcop.dvd_of_dvd_mul_right hd
  have hu : IsUnit r.den := hm r.den (by simpa [pow_two] using hdm)
  have h1' : r.den = 1 := Nat.isUnit_iff.1 hu
  refine ⟨r.num.natAbs, ?_⟩
  rw [h1'] at h3
  simpa using h3

/-- the trigonometric values of Example 6.1 -/
theorem sines61 :
    sin A61 = 39 * (√3 / 98) ∧ sin (π / 3 - A61) = 16 * (√3 / 98) ∧ sin B61 = 55 * (√3 / 98) ∧
    sin (π / 3) = 49 * (√3 / 98) ∧ sin (2 * π / 3) = 49 * (√3 / 98) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold A61; exact ex61_S.1
  · unfold A61; exact ex61_S.2.1
  · unfold B61; exact ex61_T.2.1
  · exact ex61_T.2.2
  · exact ex61_S.2.2

/-- **The count relation for every labelled dissection.**  Tile `(A61, pi/3 - A61, 2 pi/3)`, target `(A61, B61, pi/3)`. -/
theorem count_core (D : CongruentDissection N)
    (m0 : D.model.angleAt 0 = A61) (m1 : D.model.angleAt 1 = π / 3 - A61) (m2 : D.model.angleAt 2 = 2 * π / 3)
    (t0 : D.target.angleAt 0 = A61) (t1 : D.target.angleAt 1 = B61) (t2 : D.target.angleAt 2 = π / 3) :
    ∃ q : ℚ, 0 < (q : ℝ) ∧ D.target.oppLen 2 = q * D.model.oppLen 2 ∧ 16 * (N : ℝ) = 55 * (q : ℝ) ^ 2 := by
  obtain ⟨sA, sM, sB, sT, sG⟩ := sines61
  have hc0 : (0 : ℝ) < √3 / 98 := by positivity
  have hc : ∀ j, ∃ q : ℚ, (q : ℝ) = sin (D.model.angleAt j) / sin (D.model.angleAt 2) := by
    intro j
    fin_cases j
    · refine ⟨39 / 49, ?_⟩
      show _ = sin (D.model.angleAt 0) / _
      rw [m0, m2, sA, sG]; push_cast; field_simp
    · refine ⟨16 / 49, ?_⟩
      show _ = sin (D.model.angleAt 1) / _
      rw [m1, m2, sM, sG]; push_cast; field_simp
    · exact ⟨1, by have := (sin_angle_pos D.model 2).ne'; simp [this]⟩
  have hsides := model_sides_rat D 2 hc
  obtain ⟨q, hq⟩ := target_side_rat D 2 hsides 2
  have hs : sin (D.target.angleAt 2) = sin (D.model.angleAt 2) := by
    rw [t2, m2, show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub]
  have hm : circD D.target / circD D.model = q := circ_ratio D 2 2 q hq hs
  have hqpos : (0 : ℝ) < q := by rw [← hm]; exact div_pos (circD_pos _) (circD_pos _)
  have hct : circD D.target = q * circD D.model := by
    rw [div_eq_iff (circD_pos D.model).ne'] at hm; exact hm
  have hA := N_area D
  unfold Psin at hA
  rw [m0, m1, m2, t0, t1, t2, sA, sM, sG, sB, sT, hct] at hA
  have hcm := circD_pos D.model
  have key : (16 * (N : ℝ) - 55 * (q : ℝ) ^ 2) * (circD D.model ^ 2 * (39 * 49 * (√3 / 98) ^ 3)) = 0 := by
    nlinarith [hA]
  have hpos : 0 < circD D.model ^ 2 * (39 * 49 * (√3 / 98) ^ 3) := by positivity
  have := (mul_eq_zero.1 key).resolve_right hpos.ne'
  exact ⟨q, hqpos, hq, by linarith⟩

/-- **The count of the second tiling of Example 6.1 is 126720 exactly when the target is 192 times the tile.** -/
theorem ex61_second_count_126720 (D : CongruentDissection N)
    (m0 : D.model.angleAt 0 = A61) (m1 : D.model.angleAt 1 = π / 3 - A61) (m2 : D.model.angleAt 2 = 2 * π / 3)
    (t0 : D.target.angleAt 0 = A61) (t1 : D.target.angleAt 1 = B61) (t2 : D.target.angleAt 2 = π / 3) :
    N = 126720 ↔ D.target.oppLen 2 = 192 * D.model.oppLen 2 := by
  obtain ⟨q, hqpos, hq, hN⟩ := count_core D m0 m1 m2 t0 t1 t2
  have hmp : 0 < D.model.oppLen 2 := by rw [oppLen_eq D.model 2]; exact mul_pos (circD_pos _) (sin_angle_pos _ _)
  constructor
  · intro h
    subst h
    have h2 : (q : ℝ) ^ 2 = 192 ^ 2 := by push_cast at hN; nlinarith [hN]
    have h3 : (q : ℝ) = 192 := by nlinarith [h2, hqpos]
    rw [hq, h3]
  · intro h
    have h3 : (q : ℝ) = 192 := by
      rw [hq] at h
      exact mul_right_cancel₀ hmp.ne' h
    rw [h3] at hN
    have : (N : ℝ) = 126720 := by nlinarith [hN]
    exact_mod_cast this

theorem sqfree55 : Squarefree 55 := by
  have h : Squarefree (5 * 11) :=
    (Nat.squarefree_mul (by norm_num)).2 ⟨Nat.prime_five.squarefree, (by norm_num : Nat.Prime 11).squarefree⟩
  simpa using h

/-- **Every dissection of `T` by the second tile of Example 6.1 has `55 k^2` tiles** (any scale, angles in any order). -/
theorem ex61_second_count_form (D : CongruentDissection N)
    (hm : [A61, π / 3 - A61, 2 * π / 3].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2])
    (ht : [A61, B61, π / 3].Perm [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2]) :
    ∃ k : ℕ, N = 55 * k ^ 2 := by
  obtain ⟨D', m0, m1, m2, t0, t1, t2⟩ := std_form D hm ht
  obtain ⟨q, -, -, hN⟩ := count_core D' m0 m1 m2 t0 t1 t2
  have h1 : (N : ℚ) = 55 * (q / 4) ^ 2 := by
    have : (16 * (N : ℚ)) = 55 * q ^ 2 := by exact_mod_cast hN
    linarith
  exact sqfree_count 55 N sqfree55 (q / 4) (by simpa using h1)

/-- the dissection of `B633NL7.ex61_exist1` by the second tile has `55 k^2` tiles; the value of `k` is not controlled by that existence theorem -/
theorem ex61_exist_second_count_form :
    ∃ (T : Erdos634.Geometry.Tri) (n : ℕ) (D : CongruentDissection n), D.target = T ∧ ¬ IsSquare n ∧
      [A61, π / 3 - A61, 2 * π / 3].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] ∧
      ∃ k : ℕ, n = 55 * k ^ 2 := by
  obtain ⟨T, hT, -, ⟨n', D', hDt', hns', hmod', -⟩⟩ := ex61_exist1
  refine ⟨T, n', D', hDt', hns', hmod', ?_⟩
  have ht : [A61, B61, π / 3].Perm [D'.target.angleAt 0, D'.target.angleAt 1, D'.target.angleAt 2] := by
    rw [hDt']; exact hT
  exact ex61_second_count_form D' hmod' ht

/-- the printed number is of the form `55 k^2`, `k = 48` -/
theorem count_126720_form : 126720 = 55 * 48 ^ 2 := by norm_num

end Erdos634.Draft.B633NL15

#print axioms Erdos634.Draft.B633NL15.sqfree_count
#print axioms Erdos634.Draft.B633NL15.count_core
#print axioms Erdos634.Draft.B633NL15.ex61_second_count_126720
#print axioms Erdos634.Draft.B633NL15.ex61_second_count_form
#print axioms Erdos634.Draft.B633NL15.ex61_exist_second_count_form
