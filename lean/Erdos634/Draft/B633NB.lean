import Mathlib
import Erdos634.Draft.B633NA

/-!
# B633N batch B: Erdos 633 (Beeson-Laczkovich-Zhang, arXiv 2604.03609 v3): Lemmas 18, 23, 24, 25 and the "commensurable angles" reduction of Section 5

NOTE, UNAUDITED.  Credit: Michael Beeson, Miklos Laczkovich, Yan X. Zhang (statements and printed proofs of 2604.03609); Cohen (Cor. 7.2.2, the transformation of Lemma 18);
Niven (Mathlib `Real.niven`, used for Lemma 23, printed source [18] Olmsted/Niven); Beeson-Rosu, Roșu, Paliy, Herdt, Snover-Waiveris-Williams.
Formalization debt, not progress on the /goal outcomes.

* `lemma23`: `theta` a rational multiple of `pi` with `cos theta in Q` gives `cos theta in {0, +-1/2, +-1}` (Mathlib `Real.niven`).
* `lemma24`: `theta` a rational multiple of `pi` with `tan(theta)^2 in Q` gives `tan(theta)^2 in {0, 1/3, 1, 3}` (printed statement, no extra hypothesis:
  at `cos theta = 0` Mathlib's `tan` is `0`, which lies in the set; the paper implicitly assumes `tan theta` defined).
* `lemma25`: `alpha + beta = pi/3` gives `sin(alpha + 2 beta) = sin alpha + sin beta`.
* `lemma18`, `lemma18_inv`: the Cohen transformation `s^2 = t^4 + a t^2 + b` to `y^2 = x^3 - 2 a x^2 + (a^2 - 4 b) x`, and its inverse for `x != 0` (any field).
* Section 5 reduction "in cases (4)-(8) we may assume the angles of T are incommensurable": for `A, B, C > 0`, `A + B + C = pi`, `A` a rational multiple of `pi`:
  `red4` (case (4) forces `A = B = C = pi/3`), `red5`, `red6`, `red7`, `red8` (cases (5)-(8) are impossible).  The paper's text assumes ALL three angles
  commensurable; here only `A` is assumed, which is stronger (the other two angles are then rational multiples of `pi` as well in each case).
-/

open Real

namespace Erdos634.Draft.B633NB

/-- **Lemma 23.** -/
theorem lemma23 {θ : ℝ} (hθ : ∃ r : ℚ, θ = r * π) (hc : ∃ q : ℚ, cos θ = q) :
    cos θ ∈ ({0, 1 / 2, -1 / 2, 1, -1} : Set ℝ) := by
  have := niven hθ hc
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this ⊢
  tauto

/-- **Lemma 24.** -/
theorem lemma24 {θ : ℝ} (hθ : ∃ r : ℚ, θ = r * π) (ht : ∃ q : ℚ, tan θ ^ 2 = q) :
    tan θ ^ 2 ∈ ({0, 1 / 3, 1, 3} : Set ℝ) := by
  by_cases hc : cos θ = 0
  · have : tan θ = 0 := by rw [Real.tan_eq_sin_div_cos, hc]; simp
    simp [this]
  · obtain ⟨q, hq⟩ := ht
    obtain ⟨r, hr⟩ := hθ
    have hkey : cos (2 * θ) * (1 + tan θ ^ 2) = 1 - tan θ ^ 2 := by
      rw [Real.tan_eq_sin_div_cos, Real.cos_two_mul]
      have := Real.sin_sq_add_cos_sq θ
      field_simp
      nlinarith [this]
    have hpos : (0 : ℝ) < 1 + tan θ ^ 2 := by positivity
    have hrat : ∃ q' : ℚ, cos (2 * θ) = q' := by
      refine ⟨(1 - q) / (1 + q), ?_⟩
      have h1 : (1 : ℝ) + q ≠ 0 := by rw [← hq]; exact hpos.ne'
      push_cast
      rw [eq_div_iff h1, ← hq]
      linarith [hkey]
    have hc2 := lemma23 ⟨2 * r, by rw [hr]; push_cast; ring⟩ hrat
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc2 ⊢
    set t := tan θ ^ 2 with ht
    rcases hc2 with h | h | h | h | h <;> rw [h] at hkey
    · right; right; left; linarith
    · right; left; linarith
    · right; right; right; linarith
    · left; linarith
    · linarith

/-- **Lemma 25.** -/
theorem lemma25 {α β : ℝ} (h : α + β = π / 3) : sin (α + 2 * β) = sin α + sin β := by
  have hα : α = π / 3 - β := by linarith
  have e : α + 2 * β = π / 3 + β := by linarith
  rw [e, hα, Real.sin_add, Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_three]
  ring

/-- **Lemma 18** (Cohen, Cor. 7.2.2). -/
theorem lemma18 {K : Type*} [Field K] (a b t s : K) (h : s ^ 2 = t ^ 4 + a * t ^ 2 + b) :
    (2 * t * (2 * t ^ 2 - 2 * s + a)) ^ 2
      = (2 * t ^ 2 - 2 * s + a) ^ 3 - 2 * a * (2 * t ^ 2 - 2 * s + a) ^ 2 + (a ^ 2 - 4 * b) * (2 * t ^ 2 - 2 * s + a) := by
  linear_combination (-4 * (2 * t ^ 2 - 2 * s + a)) * h

/-- The inverse of the transformation of Lemma 18 (`x != 0`; characteristic zero). -/
theorem lemma18_inv {K : Type*} [Field K] [CharZero K] (a b x y : K) (hx : x ≠ 0)
    (h : y ^ 2 = x ^ 3 - 2 * a * x ^ 2 + (a ^ 2 - 4 * b) * x) :
    ∃ t s : K, t = y / (2 * x) ∧ s = (y / (2 * x)) ^ 2 - (x - a) / 2 ∧ s ^ 2 = t ^ 4 + a * t ^ 2 + b ∧
      x = 2 * t ^ 2 - 2 * s + a ∧ y = 2 * t * x := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  set u := y / (2 * x) with hu
  have hy : y = 2 * x * u := by rw [hu]; field_simp
  have h4 : 4 * x * u ^ 2 = (x - a) ^ 2 - 4 * b := by
    apply mul_left_cancel₀ hx
    rw [hy] at h
    linear_combination h
  refine ⟨u, u ^ 2 - (x - a) / 2, rfl, rfl, ?_, by ring, by rw [hy]; ring⟩
  linear_combination (-1 / 4 : K) * h4

/-! ### the commensurable-angle reduction of Section 5 -/

theorem sqrt3_irr : Irrational (√3) := by
  simpa using (Nat.prime_three.irrational_sqrt)

theorem cos_cases {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π)
    (hc : cos θ ∈ ({0, 1 / 2, -1 / 2, 1, -1} : Set ℝ)) : θ = π / 2 ∨ θ = π / 3 ∨ θ = 2 * π / 3 := by
  have hpi := pi_pos
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with h | h | h | h | h
  · left
    exact Real.injOn_cos ⟨h0.le, hπ.le⟩ ⟨by linarith, by linarith⟩ (by rw [h, Real.cos_pi_div_two])
  · right; left
    exact Real.injOn_cos ⟨h0.le, hπ.le⟩ ⟨by linarith, by linarith⟩ (by rw [h, Real.cos_pi_div_three])
  · right; right
    refine Real.injOn_cos ⟨h0.le, hπ.le⟩ ⟨by linarith, by linarith⟩ ?_
    rw [h, show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  · exfalso
    have := Real.injOn_cos ⟨h0.le, hπ.le⟩ ⟨le_refl 0, hpi.le⟩ (by rw [h, Real.cos_zero] : cos θ = cos 0)
    linarith
  · exfalso
    have := Real.injOn_cos ⟨h0.le, hπ.le⟩ ⟨hpi.le, le_refl π⟩ (by rw [h, Real.cos_pi] : cos θ = cos π)
    linarith

/-- If `sqrt 3 tan(A/2)` is rational and `A` is a rational multiple of `pi` (`0 < A < pi`), then `A = pi/3` or `A = 2 pi/3`. -/
theorem tan_case {A : ℝ} (h0 : 0 < A) (hπ : A < π) (hq : ∃ q : ℚ, A = q * π)
    (hr : ∃ r : ℚ, (r : ℝ) = √3 * tan (A / 2)) : A = π / 3 ∨ A = 2 * π / 3 := by
  have hpi := pi_pos
  obtain ⟨q, hq⟩ := hq
  obtain ⟨r, hr⟩ := hr
  have hs3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3p : 0 < √3 := by positivity
  have ht2 : tan (A / 2) ^ 2 = ((r ^ 2 / 3 : ℚ) : ℝ) := by
    have h3 : (r : ℝ) ^ 2 = 3 * tan (A / 2) ^ 2 := by rw [hr, mul_pow, hs3]
    push_cast; rw [h3]; ring
  have hmem := lemma24 ⟨q / 2, by rw [hq]; push_cast; ring⟩ ⟨_, ht2⟩
  have hpos : 0 < tan (A / 2) := Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  have hmono := Real.strictMonoOn_tan
  rcases hmem with h | h | h | h
  · exact absurd h (by positivity)
  · left
    have e : tan (A / 2) = tan (π / 6) := by
      rw [Real.tan_pi_div_six]
      have : (tan (A / 2)) ^ 2 = (1 / √3) ^ 2 := by rw [h]; field_simp; rw [hs3]
      exact (pow_left_inj₀ hpos.le (by positivity) two_ne_zero).1 this
    have m1 : A / 2 ∈ Set.Ioo (-(π / 2)) (π / 2) := ⟨by linarith, by linarith⟩
    have m2 : π / 6 ∈ Set.Ioo (-(π / 2)) (π / 2) := ⟨by linarith, by linarith⟩
    have := hmono.injOn m1 m2 e
    linarith
  · exfalso
    have hr2 : (r : ℝ) ^ 2 = 3 := by
      rw [hr, mul_pow, hs3, h]; ring
    have hirr := sqrt3_irr
    apply hirr
    refine ⟨|r|, ?_⟩
    have : (|(r : ℝ)|) = √3 := by
      rw [← Real.sqrt_sq_eq_abs, hr2]
    push_cast; exact this
  · right
    have e : tan (A / 2) = tan (π / 3) := by
      rw [Real.tan_pi_div_three]
      have : (tan (A / 2)) ^ 2 = (√3) ^ 2 := by rw [h, hs3]
      exact (pow_left_inj₀ hpos.le hs3p.le two_ne_zero).1 this
    have m1 : A / 2 ∈ Set.Ioo (-(π / 2)) (π / 2) := ⟨by linarith, by linarith⟩
    have m2 : π / 3 ∈ Set.Ioo (-(π / 2)) (π / 2) := ⟨by linarith, by linarith⟩
    have := hmono.injOn m1 m2 e
    linarith

/-- Case (4) with commensurable `A`: the triangle is equilateral. -/
theorem red4 {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hs : A + B + C = π) (hC : C = π / 3)
    (hq : ∃ q : ℚ, A = q * π) (hr : ∃ r : ℚ, (r : ℝ) = √3 * tan (A / 2)) : A = π / 3 ∧ B = π / 3 := by
  have hpi := pi_pos
  rcases tan_case hA (by linarith) hq hr with h | h
  · exact ⟨h, by linarith⟩
  · exfalso; linarith

/-- Case (5) with commensurable `A` is impossible. -/
theorem red5 {A B C : ℝ} (hA : 0 < A) (hC : 0 < C) (hs : A + B + C = π) (hB : B = 2 * A)
    (hq : ∃ q : ℚ, A = q * π) (hr : ∃ r : ℚ, (r : ℝ) = √3 * tan (A / 2)) : False := by
  have hpi := pi_pos
  rcases tan_case hA (by linarith) hq hr with h | h <;> linarith

theorem cos_two_eq (θ : ℝ) : cos (2 * θ) = 1 - 2 * sin θ ^ 2 := by
  have h1 := Real.sin_sq_add_cos_sq θ
  have h2 := Real.cos_two_mul θ
  nlinarith

/-- Case (6) with commensurable `A` is impossible. -/
theorem red6 {A B C : ℝ} (hA : 0 < A) (hC : 0 < C) (hs : A + B + C = π) (hB : B = 2 * A)
    (hq : ∃ q : ℚ, A = q * π) (hr : ∃ q : ℚ, (q : ℝ) = sin (A / 2)) : False := by
  have hpi := pi_pos
  obtain ⟨q, hq'⟩ := hq
  obtain ⟨r, hr'⟩ := hr
  have hcos : ∃ q' : ℚ, cos A = q' := by
    refine ⟨1 - 2 * r ^ 2, ?_⟩
    have := cos_two_eq (A / 2)
    rw [show 2 * (A / 2) = A by ring] at this
    push_cast; rw [this, hr']
  have hmem := lemma23 ⟨q, hq'⟩ hcos
  rcases cos_cases hA (by linarith) hmem with h | h | h <;> linarith

/-- Case (7) with commensurable `A` is impossible. -/
theorem red7 {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hs : A + B + C = π) (hCA : C = A / 2 + B)
    (hq : ∃ q : ℚ, A = q * π) (hr : ∃ M K : ℤ, K ≠ 0 ∧ 2 * sin (A / 4) = (M : ℝ) / K) : False := by
  have hpi := pi_pos
  obtain ⟨q, hq'⟩ := hq
  obtain ⟨M, K, hK, hMK⟩ := hr
  have hcos : ∃ q' : ℚ, cos (A / 2) = q' := by
    refine ⟨1 - (M / K) ^ 2 / 2, ?_⟩
    have := cos_two_eq (A / 4)
    rw [show 2 * (A / 4) = A / 2 by ring] at this
    have hs4 : sin (A / 4) = ((M : ℝ) / K) / 2 := by linarith
    push_cast; rw [this, hs4]; ring
  have hmem := lemma23 ⟨q / 2, by rw [hq']; push_cast; ring⟩ hcos
  rcases cos_cases (θ := A / 2) (by linarith) (by linarith) hmem with h | h | h <;> linarith

/-- Case (8) with commensurable `A` is impossible. -/
theorem red8 {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hs : A + B + C = π) (hCA : C = 2 * A + B / 2)
    (hq : ∃ q : ℚ, A = q * π) (hr : ∃ r : ℚ, (r : ℝ) = √3 * tan (A / 2)) : False := by
  have hpi := pi_pos
  rcases tan_case hA (by linarith) hq hr with h | h <;> linarith

#print axioms lemma23
#print axioms lemma24
#print axioms lemma25
#print axioms lemma18
#print axioms lemma18_inv
#print axioms red4
#print axioms red5
#print axioms red6
#print axioms red7
#print axioms red8

end Erdos634.Draft.B633NB
