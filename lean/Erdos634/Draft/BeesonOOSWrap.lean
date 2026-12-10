import Mathlib

/-!
# Wrapper file for the seven "OUT OF SCOPE" Beeson-map rows (BM-OOS), NOTE / UNAUDITED, 2026-10-24

Credit: Beeson (1206.1974v7 Lemmas 4.1, 4.2, 4.4, 4.5; 1206.2229v4 Definition 14), Beeson-Rosu
(2607.23453v2 Lemma 10, Definition 10.2); Zhang, Laczkovich for the surrounding project.
Formalization debt about third-party statements; not progress on the /goal outcomes.

Printed statements are quoted in `internal working notes`.  Printed Lemma 4.4 ("the integer solutions
have the form (m^2-k^2, 2mk, m^2+k^2)") is false as written (it omits scaling and the swap); `lemma44_printed_false`
exhibits (6,8,10), and `lemma44_classification`/`lemma44_primitive` give the corrected (Mathlib) forms.
-/

namespace Erdos634.Draft.BeesonOOSWrap

/-! ### Lemma 4.1 -/

theorem lemma41 (N b a : ℕ) (hN : 0 < N) (h : N = b ^ 2 * a) (ha : Squarefree a) :
    (∃ x y : ℕ, N = x ^ 2 + y ^ 2) ↔ ∀ q : ℕ, q.Prime → q % 4 = 3 → ¬ q ∣ a := by
  have ha0 : a ≠ 0 := by rintro rfl; simp at h; omega
  have hb0 : b ≠ 0 := by rintro rfl; simp at h; omega
  have key : ∀ q : ℕ, q.Prime → (Even (padicValNat q N) ↔ ¬ q ∣ a) := by
    intro q hq
    haveI : Fact q.Prime := ⟨hq⟩
    have hv : padicValNat q N = 2 * padicValNat q b + padicValNat q a := by
      rw [h, padicValNat.mul (pow_ne_zero 2 hb0) ha0, padicValNat.pow 2 hb0]
    by_cases hd : q ∣ a
    · have h1 : padicValNat q a = 1 := by
        have hge : 1 ≤ padicValNat q a := (padicValNat_dvd_iff_le ha0).1 (by simpa using hd)
        have hle : padicValNat q a ≤ 1 := by
          by_contra hlt
          have h2 : q ^ 2 ∣ a := (padicValNat_dvd_iff_le ha0).2 (by omega)
          have : q * q ∣ a := by simpa [pow_two] using h2
          exact hq.one_lt.ne' (Nat.isUnit_iff.1 (ha q this))
        omega
      rw [hv, h1]
      simp only [hd, not_true_eq_false, iff_false, Nat.not_even_iff_odd]
      exact ⟨padicValNat q b, by ring⟩
    · rw [hv, padicValNat.eq_zero_of_not_dvd hd]
      simp [hd]
  rw [Nat.eq_sq_add_sq_iff]
  constructor
  · intro H q hq h3 hqa
    have hqN : q ∈ N.primeFactors := by
      refine Nat.mem_primeFactors.2 ⟨hq, ?_, hN.ne'⟩
      rw [h]; exact Dvd.dvd.mul_left hqa _
    exact (key q hq).1 (H q hqN h3) hqa
  · intro H q hq h3
    exact (key q (Nat.prime_of_mem_primeFactors hq)).2 (H q (Nat.prime_of_mem_primeFactors hq) h3)

/-! ### Lemma 4.2 -/

theorem lemma42 (N : ℕ) :
    (∃ x y : ℕ, N = x ^ 2 + y ^ 2) ↔ (∃ x y : ℕ, 2 * N = x ^ 2 + y ^ 2) := by
  constructor
  · rintro ⟨p, q, rfl⟩
    refine ⟨Int.natAbs ((p : ℤ) - q), p + q, ?_⟩
    zify
    rw [sq_abs]; ring
  · rintro ⟨x, y, h⟩
    have hpar : (x : ℤ) % 2 = (y : ℤ) % 2 := by
      have h2 : ((x : ℤ) ^ 2 + (y : ℤ) ^ 2) % 2 = 0 := by
        have : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 = 2 * (N : ℤ) := by exact_mod_cast h.symm
        omega
      rcases Int.emod_two_eq_zero_or_one x with hx | hx <;>
        rcases Int.emod_two_eq_zero_or_one y with hy | hy
      · omega
      · exfalso; simp [pow_two, Int.add_emod, Int.mul_emod, hx, hy] at h2
      · exfalso; simp [pow_two, Int.add_emod, Int.mul_emod, hx, hy] at h2
      · omega
    obtain ⟨s, hs⟩ : ∃ s : ℤ, (x : ℤ) + y = 2 * s := ⟨((x : ℤ) + y) / 2, by omega⟩
    obtain ⟨t, ht⟩ : ∃ t : ℤ, (x : ℤ) - y = 2 * t := ⟨((x : ℤ) - y) / 2, by omega⟩
    refine ⟨s.natAbs, t.natAbs, ?_⟩
    have h' : (2 * N : ℤ) = x ^ 2 + y ^ 2 := by exact_mod_cast h
    zify
    rw [sq_abs, sq_abs]
    nlinarith [hs, ht]

/-! ### Lemma 4.4 (corrected) -/

/-- Printed Lemma 4.4 taken literally is false: `(6,8,10)` is a solution but not of the printed shape. -/
theorem lemma44_printed_false :
    (6 : ℤ) ^ 2 + 8 ^ 2 = 10 ^ 2 ∧
      ¬ ∃ m k : ℤ, 6 = m ^ 2 - k ^ 2 ∧ 8 = 2 * m * k ∧ 10 = m ^ 2 + k ^ 2 := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨m, k, h1, h2, h3⟩
  have hm : m ^ 2 = 8 := by linarith
  have hm3 : m ≤ 3 := by nlinarith
  have hm3' : -3 ≤ m := by nlinarith
  interval_cases m <;> omega

/-- Corrected Lemma 4.4, all integer solutions: up to a scalar `k` and swapping the legs. -/
theorem lemma44_classification {x y z : ℤ} :
    x ^ 2 + y ^ 2 = z ^ 2 ↔
      ∃ k m n : ℤ,
        (x = k * (m ^ 2 - n ^ 2) ∧ y = k * (2 * m * n) ∨
            x = k * (2 * m * n) ∧ y = k * (m ^ 2 - n ^ 2)) ∧
          (z = k * (m ^ 2 + n ^ 2) ∨ z = -k * (m ^ 2 + n ^ 2)) := by
  have e : x ^ 2 + y ^ 2 = z ^ 2 ↔ PythagoreanTriple x y z := by simp only [PythagoreanTriple, sq]
  rw [e]; exact PythagoreanTriple.classification

/-- Corrected Lemma 4.4, primitive solutions with `x` odd, `z > 0`: exactly the printed shape. -/
theorem lemma44_primitive {x y z : ℤ} (h : x ^ 2 + y ^ 2 = z ^ 2) (hg : Int.gcd x y = 1)
    (hx : x % 2 = 1) (hz : 0 < z) :
    ∃ m n : ℤ, x = m ^ 2 - n ^ 2 ∧ y = 2 * m * n ∧ z = m ^ 2 + n ^ 2 ∧ Int.gcd m n = 1 :=
  let ⟨m, n, h1, h2, h3, h4, _⟩ := PythagoreanTriple.coprime_classification' (by simp only [PythagoreanTriple, ← sq]; exact h) hg hx hz
  ⟨m, n, h1, h2, h3, h4⟩

/-! ### Lemma 4.5 -/

theorem lemma45 (n : ℕ) (p q s t : ℚ) (h : (n : ℚ) = p ^ 2 + s ^ 2) :
    ∃ x y : ℕ, n = x ^ 2 + y ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, 0, rfl⟩
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
  have hp : p ^ 2 + s ^ 2 ≠ 0 := by rw [← h]; exact hnQ.ne'
  -- clear denominators: D^2 n = A^2 + B^2 with integers A, B
  set D : ℕ := p.den * s.den with hD
  have hDpos : 0 < D := Nat.mul_pos p.den_pos s.den_pos
  set A : ℤ := p.num * s.den with hA
  set B : ℤ := s.num * p.den with hB
  have hDQ : ((D : ℕ) : ℚ) ^ 2 * n = (A : ℚ) ^ 2 + (B : ℚ) ^ 2 := by
    have hp' : p = p.num / p.den := (Rat.num_div_den p).symm
    have hs' : s = s.num / s.den := (Rat.num_div_den s).symm
    have h1 : (p.den : ℚ) ≠ 0 := by exact_mod_cast p.den_pos.ne'
    have h2 : (s.den : ℚ) ≠ 0 := by exact_mod_cast s.den_pos.ne'
    rw [h, hp', hs']
    simp only [hD, hA, hB]
    push_cast
    field_simp
  have hDZ : (D : ℤ) ^ 2 * n = A ^ 2 + B ^ 2 := by exact_mod_cast hDQ
  -- now apply the two-squares criterion to M = D^2 n = |A|^2 + |B|^2
  have hM : ∃ x y : ℕ, D ^ 2 * n = x ^ 2 + y ^ 2 := by
    refine ⟨A.natAbs, B.natAbs, ?_⟩
    have : ((D ^ 2 * n : ℕ) : ℤ) = ((A.natAbs ^ 2 + B.natAbs ^ 2 : ℕ) : ℤ) := by
      push_cast
      rw [sq_abs, sq_abs]; exact hDZ
    exact_mod_cast this
  rw [Nat.eq_sq_add_sq_iff] at hM ⊢
  intro q hq h3
  haveI : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
  have hqM : q ∈ (D ^ 2 * n).primeFactors := by
    refine Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primeFactors hq, ?_, by positivity⟩
    exact Dvd.dvd.mul_left (Nat.dvd_of_mem_primeFactors hq) _
  have := hM q hqM h3
  rw [padicValNat.mul (by positivity) hn.ne', padicValNat.pow 2 hDpos.ne'] at this
  rcases this with ⟨r, hr⟩
  exact ⟨r - padicValNat q D, by omega⟩

/-! ### Definition 14 (1206.2229v4) and Definition 10.2 (Beeson-Rosu) -/

/-- Integer tile sides with no common factor. -/
def PrimitiveSides (a b c : ℤ) : Prop := Int.gcd (Int.gcd a b) c = 1

/-- Every positive integer triple is a positive multiple of a primitive one (so `s = a/c` can be
taken in lowest terms with integer sides of no common factor). -/
theorem exists_primitive (x y z : ℕ) (hx : 0 < x) :
    ∃ g a b c : ℕ, 0 < g ∧ x = g * a ∧ y = g * b ∧ z = g * c ∧ PrimitiveSides a b c := by
  set g := Nat.gcd (Nat.gcd x y) z with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ hx)
  obtain ⟨a, ha⟩ : g ∣ x := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  obtain ⟨b, hb⟩ : g ∣ y := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  obtain ⟨c, hc⟩ : g ∣ z := Nat.gcd_dvd_right _ _
  refine ⟨g, a, b, c, hgpos, ha, hb, hc, ?_⟩
  unfold PrimitiveSides
  have h : Nat.gcd (Nat.gcd (g * a) (g * b)) (g * c) = g * Nat.gcd (Nat.gcd a b) c := by
    rw [Nat.gcd_mul_left, Nat.gcd_mul_left]
  have h2 : g = g * Nat.gcd (Nat.gcd a b) c := by
    conv_lhs => rw [hg, ha, hb, hc]
    exact h
  have : Nat.gcd (Nat.gcd a b) c = 1 := by
    have := Nat.eq_of_mul_eq_mul_left hgpos (by linarith : g * Nat.gcd (Nat.gcd a b) c = g * 1)
    exact this
  simpa [Int.gcd, Int.natAbs_natCast] using this

/-- Scaling factors of Definition 14: `λ = Y / sin α`, `κ = a / sin α`, `μ = λ / κ`. -/
noncomputable def scalingLambda (Y α : ℝ) : ℝ := Y / Real.sin α
noncomputable def scalingKappa (a α : ℝ) : ℝ := a / Real.sin α
noncomputable def scalingMu (Y a α : ℝ) : ℝ := scalingLambda Y α / scalingKappa a α

/-- `μ = Y / a` (used in Lemma 51: `X = μ c`, `Y = μ a`). -/
theorem scalingMu_eq (Y a α : ℝ) (hs : Real.sin α ≠ 0) (ha : a ≠ 0) : scalingMu Y a α = Y / a := by
  unfold scalingMu scalingLambda scalingKappa
  field_simp

/-- Definition 10.2: an edge decomposition of a length `ℓ` is `(p,q,r)` with `p a + q b + r c = ℓ`. -/
def IsEdgeDecomp (a b c ℓ : ℝ) (p q r : ℕ) : Prop := (p : ℝ) * a + q * b + r * c = ℓ

theorem edgeDecomp_mul_a (a b c : ℝ) (n : ℕ) : IsEdgeDecomp a b c (n * a) n 0 0 := by
  simp [IsEdgeDecomp]

theorem edgeDecomp_mul_b (a b c : ℝ) (n : ℕ) : IsEdgeDecomp a b c (n * b) 0 n 0 := by
  simp [IsEdgeDecomp]

theorem edgeDecomp_mul_c (a b c : ℝ) (n : ℕ) : IsEdgeDecomp a b c (n * c) 0 0 n := by
  simp [IsEdgeDecomp]

theorem edgeDecomp_add {a b c ℓ ℓ' : ℝ} {p q r p' q' r' : ℕ} (h : IsEdgeDecomp a b c ℓ p q r)
    (h' : IsEdgeDecomp a b c ℓ' p' q' r') : IsEdgeDecomp a b c (ℓ + ℓ') (p + p') (q + q') (r + r') := by
  unfold IsEdgeDecomp at *; push_cast; linarith

/-! ### Lemma 10 (Beeson-Rosu) -/

open EuclideanGeometry in
/-- Lemma 10: `γ = 2π/3 ↔ c² = a² + ab + b²`, plus the displayed identities and `α, β < π/3`.
`a = |BC|`, `b = |CA|`, `c = |AB|`, `α = ∠CAB`, `β = ∠ABC`, `γ = ∠BCA`. -/
theorem lemma10 {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P] (A B C : P) (hAC : A ≠ C) (hBC : B ≠ C) :
    (∠ A C B = 2 * Real.pi / 3 ↔
        dist A B ^ 2 = dist B C ^ 2 + dist B C * dist A C + dist A C ^ 2) ∧
      (∠ A C B = 2 * Real.pi / 3 →
        dist A B ^ 2 - dist B C ^ 2 = dist A C * (dist B C + dist A C) ∧
        dist A B ^ 2 - dist A C ^ 2 = dist B C * (dist B C + dist A C) ∧
        ∠ C A B < Real.pi / 3 ∧ ∠ A B C < Real.pi / 3) := by
  have hb : 0 < dist A C := dist_pos.2 hAC
  have ha : 0 < dist B C := dist_pos.2 hBC
  have hlaw := law_cos A C B
  have hcos2 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  have hrange0 : 0 ≤ ∠ A C B := angle_nonneg _ _ _
  have hrangeπ : ∠ A C B ≤ Real.pi := angle_le_pi _ _ _
  have hiff : ∠ A C B = 2 * Real.pi / 3 ↔
      dist A B ^ 2 = dist B C ^ 2 + dist B C * dist A C + dist A C ^ 2 := by
    constructor
    · intro h
      rw [h, hcos2] at hlaw
      nlinarith [hlaw]
    · intro h
      have hc : Real.cos (∠ A C B) = -1 / 2 := by
        have h1 : 2 * dist A C * dist B C * Real.cos (∠ A C B) = -(dist A C * dist B C) := by
          nlinarith [hlaw, h]
        have hne : dist A C * dist B C ≠ 0 := by positivity
        have hne2 : 2 * dist A C * dist B C ≠ 0 := by positivity
        apply mul_left_cancel₀ hne2
        linear_combination h1
      apply Real.injOn_cos ⟨hrange0, hrangeπ⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩
      rw [hc, hcos2]
  refine ⟨hiff, fun h => ?_⟩
  have hc := hiff.1 h
  refine ⟨by nlinarith [hc], by nlinarith [hc], ?_⟩
  have hsum := angle_add_angle_add_angle_eq_pi (p₁ := A) (p₂ := C) B hAC.symm
  have hnc : ¬ Collinear ℝ ({A, C, B} : Set P) := by
    rw [collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi]
    rintro (h1 | h1 | h1 | h1)
    · exact hAC h1
    · exact hBC h1
    · rw [h] at h1; linarith [Real.pi_pos]
    · rw [h] at h1; linarith [Real.pi_pos]
  have hnc1 : ¬ Collinear ℝ ({C, A, B} : Set P) := by
    rwa [Set.insert_comm]
  have hnc2 : ¬ Collinear ℝ ({A, B, C} : Set P) := by
    have : ({A, B, C} : Set P) = {A, C, B} := by rw [Set.pair_comm B C]
    rwa [this]
  have p1 : 0 < ∠ C A B := angle_pos_of_not_collinear hnc1
  have p2 : 0 < ∠ A B C := angle_pos_of_not_collinear hnc2
  rw [angle_comm C B A, angle_comm B A C] at hsum
  rw [h] at hsum
  constructor <;> linarith [Real.pi_pos]

/-! ### Witnesses (hypotheses satisfiable) -/

/-- Lemma 4.1: `N = 5 = 1^2 * 5`, squarefree part 5, no prime `3 mod 4`; and `N = 21` has `3 | 21`. -/
theorem witness41 : (∃ x y : ℕ, 5 = x ^ 2 + y ^ 2) ∧ (¬ ∃ x y : ℕ, 21 = x ^ 2 + y ^ 2) := by
  refine ⟨⟨1, 2, by norm_num⟩, ?_⟩
  rintro ⟨x, y, h⟩
  have hx : x ≤ 4 := by nlinarith
  have hy : y ≤ 4 := by nlinarith
  interval_cases x <;> interval_cases y <;> omega

/-- Lemma 4.1 instance (RHS side): `21 = 1^2 * 21` is squarefree and `3 | 21`, so not a sum of two squares. -/
theorem witness41b : ¬ ∃ x y : ℕ, 21 = x ^ 2 + y ^ 2 := witness41.2

theorem witness45 : ∃ x y : ℕ, 5 = x ^ 2 + y ^ 2 := lemma45 5 1 1 2 1 (by norm_num)

theorem witness42 : ∃ x y : ℕ, 2 * 5 = x ^ 2 + y ^ 2 := (lemma42 5).1 ⟨1, 2, by norm_num⟩

/-- Lemma 10 hypotheses and the 120-degree hypothesis are satisfied (`a = b = 1`, `c = sqrt 3`). -/
theorem witness10 :
    ∃ A B C : EuclideanSpace ℝ (Fin 2), A ≠ C ∧ B ≠ C ∧
      EuclideanGeometry.angle A C B = 2 * Real.pi / 3 := by
  set A : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  set B : EuclideanSpace ℝ (Fin 2) := !₂[-1 / 2, Real.sqrt 3 / 2]
  set C : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hAC : dist A C = 1 := by
    rw [EuclideanSpace.dist_eq]; simp [A, C, Fin.sum_univ_two]
  have hBC : dist B C = 1 := by
    rw [EuclideanSpace.dist_eq]; simp [B, C, Fin.sum_univ_two]
    rw [abs_of_nonneg (Real.sqrt_nonneg 3), div_pow, h3]; norm_num
  have hAB : dist A B ^ 2 = 3 := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
    simp [A, B, Fin.sum_univ_two, Real.dist_eq, sq_abs]
    rw [div_pow, h3]; norm_num
  have hAC' : A ≠ C := by intro h; rw [h] at hAC; simp at hAC
  have hBC' : B ≠ C := by intro h; rw [h] at hBC; simp at hBC
  refine ⟨A, B, C, hAC', hBC', ?_⟩
  exact ((lemma10 A B C hAC' hBC').1).2 (by rw [hAB, hAC, hBC]; norm_num)

end Erdos634.Draft.BeesonOOSWrap
