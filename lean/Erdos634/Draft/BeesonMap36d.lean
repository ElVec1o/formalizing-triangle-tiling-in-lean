import Mathlib
import Erdos634.Draft.BeesonMap36b
import Erdos634.Draft.BeesonMap36c
import Erdos634.Draft.BeesonFan3L75

/-!
# Beeson 1206.1974 v7, Theorem 7.8, RATIONAL ANGLE BRANCH on a real `CongruentDissection` (batch 36d)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemmas 4.3, 7.4, Theorem 7.6, 7.8), Beeson-Rosu, Laczkovich, Zhang, Paliy.
Formalization debt, not progress on the /goal outcomes.

`rat_branch`: a real `CongruentDissection` (any `N`, reflections allowed) whose tile has angles `(alpha, beta, pi/2)`, whose target has
angles `(beta, beta, 2 alpha)` (isosceles, base angles `beta`), with `alpha` a rational multiple of `pi`, has `N` a square,
twice a square, or `6 k^2`.  Route: relabel+scale (`normal_form`), `BeesonFan3.l74_full` (Lemma 7.4: either `a, b in Q(lam)`, or
`AB` is made of `a` edges, `a = lam/p`), `lemma43_both` (angles `pi/3, pi/4, pi/6`), then arithmetic (`quad_sqrt`, `half_cases`).
This is the content of Beeson Thm 7.6 + the rational part of Thm 7.8; it uses no Lemma 7.5.
PRINTED GAP (Thm 7.6, Case 1, `alpha = beta = pi/4`): the printed line "N = (p+r)^2/2 by the previous two lines" is wrong
(`N = 2 X^2` and `X = (p+r)/sqrt 2` give `N = (p+r)^2`), and the conclusion drawn from it, "2N is a rational square, hence N is even,
conclusion (i)", does not match the stated case (ii) "N is a square".  The correct value `N = (p+r)^2` is what is used here.
-/

open scoped Classical

namespace Erdos634.BeesonMap36

open Erdos634.Geometry Erdos634.EdgeWordConversion Erdos634.Draft.LaczFormal Erdos634.Draft.TheoremPConditional
  Erdos634.BeesonFan3 IntermediateField

theorem two_of_sq {N m : ℕ} (h : 2 * N = m * m) : ∃ k : ℕ, N = 2 * k ^ 2 := by
  have h2 : 2 ∣ m * m := ⟨N, by omega⟩
  have h2' : 2 ∣ m := (Nat.Prime.dvd_mul Nat.prime_two).mp h2 |>.elim id id
  obtain ⟨k, rfl⟩ := h2'
  refine ⟨k, ?_⟩
  have : 2 * N = 2 * (2 * k ^ 2) := by rw [h]; ring
  exact Nat.eq_of_mul_eq_mul_left (by norm_num) this

/-- `N` is positive for a congruent dissection. -/
theorem N_pos {N : ℕ} (D : CongruentDissection N) : 0 < N := by
  rcases Nat.eq_zero_or_pos N with h | h
  · exfalso
    subst h
    have := Erdos634.Geometry.Row3.RP.abs_det_target D
    have hd := abs_pos.mpr D.target.det_ne_zero
    simp at this
    exact absurd this D.target.det_ne_zero
  · exact h

theorem rat_branch {N : ℕ} (D : CongruentDissection N) {α β : ℝ} (ht : TileAngles D α β (Real.pi / 2))
    (hg : TgtAngles D β β (2 * α)) (hq : ∃ q : ℚ, α = q * Real.pi) :
    IsSquare N ∨ (∃ k : ℕ, N = 2 * k ^ 2) ∨ (∃ k : ℕ, N = 6 * k ^ 2) := by
  obtain ⟨q, hqα⟩ := hq
  obtain ⟨D', hright, hc, hiso, hbase, m0, m1, m2, t0, t2, t1⟩ := normal_form D ht hg
  have hN0 : 0 < N := N_pos D
  have hα0 : 0 < α := by
    rw [← m2]; exact Erdos634.MarchFlank.cornerAngle_pos D'.model 2
  have hβ0 : 0 < β := by
    rw [← m0]; exact Erdos634.MarchFlank.cornerAngle_pos D'.model 0
  have hsum := D'.model.angleAt_sum
  rw [m0, m1, m2] at hsum
  have hpi := Real.pi_pos
  have hα2 : α < Real.pi / 2 := by linarith
  have hβα : β = Real.pi / 2 - α := by linarith
  -- c = 1, sides a = sin alpha, b = cos alpha
  have hcirc : Erdos634.Geometry.A1Field.circD D'.model = 1 := by
    have h1 := Erdos634.Geometry.A1Field.oppLen_eq D'.model 1
    have e2 : sideLen D' 2 = D'.model.oppLen 1 := rfl
    rw [← e2, hc, m1, Real.sin_pi_div_two] at h1
    linarith
  have ha : sideLen D' 0 = Real.sin α := by
    have h1 := Erdos634.Geometry.A1Field.oppLen_eq D'.model 2
    have e0 : sideLen D' 0 = D'.model.oppLen 2 := rfl
    rw [← e0, hcirc, m2] at h1
    linarith
  have hb : sideLen D' 1 = Real.cos α := by
    have h1 := Erdos634.Geometry.A1Field.oppLen_eq D'.model 0
    have e1 : sideLen D' 1 = D'.model.oppLen 0 := rfl
    rw [← e1, hcirc, m0, hβα, Real.sin_pi_div_two_sub] at h1
    linarith
  set lam : ℝ := Real.sqrt ((N : ℝ) / 2) with hlamdef
  have hlam0 : 0 < lam := Real.sqrt_pos.mpr (by positivity)
  have hlam : 2 * lam ^ 2 = N := by
    rw [hlamdef, Real.sq_sqrt (by positivity)]; ring
  by_cases hirr : Irrational lam
  swap
  · -- lam rational: N is twice a square
    right; left
    have hr : lam ∈ Set.range ((↑) : ℚ → ℝ) := not_not.mp hirr
    obtain ⟨r, hr⟩ := hr
    have hsq : ((2 * N : ℕ) : ℚ) = (2 * r) * (2 * r) := by
      have : ((2 * N : ℕ) : ℝ) = ((2 * r : ℚ) : ℝ) * ((2 * r : ℚ) : ℝ) := by
        push_cast; rw [hr]; nlinarith [hlam]
      exact_mod_cast this
    have hIs : IsSquare ((2 * N : ℕ) : ℚ) := ⟨2 * r, hsq⟩
    obtain ⟨m, hm⟩ := Rat.isSquare_natCast_iff.mp hIs
    exact two_of_sq hm
  · rcases l74_full D' hirr hlam0 hlam hright hc hiso hbase with ⟨hia, hib⟩ | ⟨p, q', r, s, t, u, -, -, -, -, hp, hap, -⟩
    · -- a, b in Q(lam)
      obtain ⟨x, y, hxy⟩ := mem_adjoin_quad hlam hia
      obtain ⟨z, w, hzw⟩ := mem_adjoin_quad hlam hib
      rw [ha] at hxy
      rw [hb] at hzw
      obtain ⟨hsi, hsd⟩ := quad_minpoly hlam hxy
      obtain ⟨hci, hcd⟩ := quad_minpoly hlam hzw
      rcases alpha_cases q hqα hα0 hα2 hsi hsd hci hcd with h | h | h
      · -- alpha = pi/3: sin = sqrt 3 / 2
        right; right
        have hs3 : Real.sqrt ((3 : ℕ) : ℝ) = ((2 * x : ℚ) : ℝ) * lam + ((2 * y : ℚ) : ℝ) := by
          have h1 : Real.sin α = Real.sqrt 3 / 2 := by rw [h]; exact Real.sin_pi_div_three
          push_cast; linarith
        obtain ⟨hx, -, hN⟩ := quad_sqrt hirr hlam Nat.prime_three hs3
        exact six_of_N3 hx hN
      · -- alpha = pi/4
        left
        have hs2 : Real.sqrt ((2 : ℕ) : ℝ) = ((2 * x : ℚ) : ℝ) * lam + ((2 * y : ℚ) : ℝ) := by
          have h1 : Real.sin α = Real.sqrt 2 / 2 := by rw [h]; exact Real.sin_pi_div_four
          push_cast; linarith
        obtain ⟨hx, -, hN⟩ := quad_sqrt hirr hlam Nat.prime_two hs2
        exact isSquare_of_N2 hx hN
      · -- alpha = pi/6: cos = sqrt 3 / 2
        right; right
        have hs3 : Real.sqrt ((3 : ℕ) : ℝ) = ((2 * z : ℚ) : ℝ) * lam + ((2 * w : ℚ) : ℝ) := by
          have h1 : Real.cos α = Real.sqrt 3 / 2 := by rw [h]; exact Real.cos_pi_div_six
          push_cast; linarith
        obtain ⟨hx, -, hN⟩ := quad_sqrt hirr hlam Nat.prime_three hs3
        exact six_of_N3 hx hN
    · -- AB made of a edges: sin alpha = lam / p
      rw [ha] at hap
      rcases half_cases hirr hlam0 hlam q hqα hα0 hα2 hp hap with h | ⟨k, hk⟩
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨k, hk⟩)

#print axioms Erdos634.BeesonMap36.rat_branch

end Erdos634.BeesonMap36
