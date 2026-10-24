import Mathlib

/-!
# Beeson TT-II (arXiv 1206.2230), Lemmas 5 and 6: the cyclotomic degree input

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.2230 Lemmas 1, 5, 6), Laczkovich, Zhang, Herdt, Rosu, Paliy.  Template: the tower
argument of `CaseA.LemmaH.totient_le_two_mul_deg` (there over Q(i)); here over Q(t), t = w + 1/w.  Formalization debt.

`deg_ge`: if `w` is a primitive `M`-th root of unity and `t = w + w⁻¹`, then `φ(M) ≤ 2 · deg_Q t`.
`li_pow`: hence the powers `1, t, …, t^(d-1)` are Q-linearly independent whenever `2 d ≤ φ(M)`.
-/

namespace Erdos634.Draft.BeesonOther1206H2

open Polynomial IntermediateField

theorem deg_ge {ω t : ℂ} {M : ℕ} (hω : IsPrimitiveRoot ω M) (hM : 0 < M) (ht : ω + ω⁻¹ = t) :
    M.totient ≤ 2 * (minpoly ℚ t).natDegree := by
  have hωZ : IsIntegral ℚ ω := (hω.isIntegral hM).tower_top
  have hω0 : ω ≠ 0 := hω.ne_zero hM.ne'
  have hinv : ω⁻¹ = ω ^ (M - 1) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ']
    rw [Nat.sub_add_cancel hM]
    exact hω.pow_eq_one
  have htI : IsIntegral ℚ t := by
    rw [← ht, hinv]; exact hωZ.add (hωZ.pow _)
  set K : IntermediateField ℚ ℂ := ℚ⟮t⟯ with hK
  haveI : FiniteDimensional ℚ K := adjoin.finiteDimensional htI
  have hωK : IsIntegral K ω := hωZ.tower_top
  set E : IntermediateField K ℂ := K⟮ω⟯
  haveI : FiniteDimensional K E := adjoin.finiteDimensional hωK
  haveI : FiniteDimensional ℚ E := Module.Finite.trans K E
  haveI : Module.Free K E := Module.Free.of_divisionRing K E
  have htower := Module.finrank_mul_finrank ℚ K E
  have hE : Module.finrank K E = (minpoly K ω).natDegree := adjoin.finrank hωK
  set x : E := ⟨ω, mem_adjoin_simple_self K ω⟩
  have hx : (minpoly ℚ x).natDegree ≤ Module.finrank ℚ E := minpoly.natDegree_le x
  have hmx : minpoly ℚ x = minpoly ℚ ω := by
    rw [← minpoly.algebraMap_eq (algebraMap E ℂ).injective x]; rfl
  have hdeg : (minpoly ℚ ω).natDegree = M.totient := by
    rw [← cyclotomic_eq_minpoly_rat hω hM, natDegree_cyclotomic]
  rw [hmx, hdeg] at hx
  rw [← htower, hE] at hx
  have hfK : Module.finrank ℚ K = (minpoly ℚ t).natDegree := adjoin.finrank htI
  -- ω is a root of X^2 - t X + 1 over K
  set t' : K := ⟨t, mem_adjoin_simple_self ℚ t⟩
  have hroot : aeval ω (X ^ 2 - C t' * X + 1 : K[X]) = 0 := by
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_one]
    have : algebraMap K ℂ t' = t := rfl
    rw [this]
    have h2 : ω ^ 2 + 1 = t * ω := by
      rw [← ht]; field_simp
    linear_combination h2
  have hne : (X ^ 2 - C t' * X + 1 : K[X]) ≠ 0 := by
    intro h; have := congrArg (Polynomial.eval 0) h; simp at this
  have hle := minpoly.degree_le_of_ne_zero K ω hne hroot
  have hdegp : (X ^ 2 - C t' * X + 1 : K[X]).natDegree = 2 := by
    have : (X ^ 2 - C t' * X + 1 : K[X]) = X ^ 2 + (-C t') * X + 1 := by ring
    rw [this]; compute_degree!
  have h2 : (minpoly K ω).natDegree ≤ 2 := by
    have := natDegree_le_natDegree hle
    omega
  calc M.totient ≤ Module.finrank ℚ K * (minpoly K ω).natDegree := hx
    _ ≤ (minpoly ℚ t).natDegree * 2 := by rw [hfK]; exact Nat.mul_le_mul_left _ h2
    _ = 2 * (minpoly ℚ t).natDegree := by ring

/-- Powers of `t = w + w⁻¹` are Q-independent up to degree `φ(M)/2`. -/
theorem li_pow {ω t : ℂ} {M : ℕ} (hω : IsPrimitiveRoot ω M) (hM : 0 < M) (ht : ω + ω⁻¹ = t) (d : ℕ)
    (hd : 2 * d ≤ M.totient) : LinearIndependent ℚ (fun k : Fin d => t ^ (k : ℕ)) := by
  have h := deg_ge hω hM ht
  have hω0 : ω ≠ 0 := hω.ne_zero hM.ne'
  have hinv : ω⁻¹ = ω ^ (M - 1) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ', Nat.sub_add_cancel hM]
    exact hω.pow_eq_one
  have htI : IsIntegral ℚ t := by
    rw [← ht, hinv]; exact ((hω.isIntegral hM).tower_top).add (((hω.isIntegral hM).tower_top).pow _)
  have hdle : d ≤ (minpoly ℚ t).natDegree := by omega
  exact (linearIndependent_pow (K := ℚ) t).comp (Fin.castLE hdle) (Fin.castLE_injective hdle)

#print axioms deg_ge
#print axioms li_pow


/-- **Q-independence of the powers of `cos(2 pi i / M)`** up to degree `d` when `2 d <= phi(M)` and `gcd(i, M) = 1`. -/
theorem li_cos (M i d : ℕ) (hM : M ≠ 0) (hi : i.Coprime M) (hd : 2 * d ≤ M.totient) (c : Fin d → ℚ)
    (h : ∑ k : Fin d, (c k : ℝ) * (Real.cos (2 * Real.pi * i / M)) ^ (k : ℕ) = 0) : ∀ k, c k = 0 := by
  have hω := Complex.isPrimitiveRoot_exp_of_coprime i M hM hi
  set x : ℝ := 2 * Real.pi * i / M with hx
  have hMpos : 0 < M := Nat.pos_of_ne_zero hM
  have he : Complex.exp (2 * ↑Real.pi * Complex.I * (↑i / ↑M)) = Complex.exp (↑x * Complex.I) := by
    congr 1; rw [hx]; push_cast; ring
  rw [he] at hω
  have ht : Complex.exp (↑x * Complex.I) + (Complex.exp (↑x * Complex.I))⁻¹ = 2 * (Real.cos x : ℂ) := by
    rw [← Complex.exp_neg, Complex.ofReal_cos, Complex.cos]
    have : -(↑x * Complex.I) = ↑x * Complex.I * (-1) := by ring
    rw [show Complex.exp (-(↑x * Complex.I)) = Complex.exp (-(↑x) * Complex.I) by congr 1; ring]
    ring
  have hli := li_pow hω hMpos ht d hd
  rw [Fintype.linearIndependent_iff] at hli
  have h2 : ∑ k : Fin d, (c k / 2 ^ (k : ℕ)) • (2 * (Real.cos x : ℂ)) ^ (k : ℕ) = 0 := by
    have hC : ((∑ k : Fin d, (c k : ℝ) * (Real.cos x) ^ (k : ℕ) : ℝ) : ℂ) = 0 := by rw [h]; simp
    push_cast at hC
    rw [← hC]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Rat.smul_def, mul_pow]
    push_cast
    field_simp
  intro k
  have := hli (fun k => c k / 2 ^ (k : ℕ)) h2 k
  have h2k : (2 : ℚ) ^ (k : ℕ) ≠ 0 := by positivity
  rcases div_eq_zero_iff.mp this with h0 | h0
  · exact h0
  · exact absurd h0 h2k

theorem sin_eq_cos_11 : Real.sin (Real.pi / 11) = Real.cos (2 * Real.pi * 9 / 44) := by
  rw [← Real.cos_pi_div_two_sub]; congr 1; ring

theorem sin_eq_cos_14 : Real.sin (Real.pi / 14) = Real.cos (2 * Real.pi * 3 / 14) := by
  rw [← Real.cos_pi_div_two_sub]; congr 1; ring

theorem tot44 : (44 : ℕ).totient = 20 := by decide
theorem tot14 : (14 : ℕ).totient = 6 := by decide

/-- **TT-II Lemma 5, algebraic input**: `1, a, ..., a^9` are Q-linearly independent for `a = sin (pi/11)`
(degree of `sin (pi/11)` over Q is 10, as the printed proof states). -/
theorem li_sin11 (c : Fin 10 → ℚ) (h : ∑ k : Fin 10, (c k : ℝ) * (Real.sin (Real.pi / 11)) ^ (k : ℕ) = 0) : ∀ k, c k = 0 := by
  rw [sin_eq_cos_11] at h
  have := li_cos 44 9 10 (by norm_num) (by norm_num) (by rw [tot44]) c
  simpa using this (by exact_mod_cast h)

/-- **TT-II Lemma 6, algebraic input**: `1, a, a^2` are Q-independent for `a = sin (pi/14)` (a cubic number). -/
theorem li_sin14 (c : Fin 3 → ℚ) (h : ∑ k : Fin 3, (c k : ℝ) * (Real.sin (Real.pi / 14)) ^ (k : ℕ) = 0) : ∀ k, c k = 0 := by
  rw [sin_eq_cos_14] at h
  have := li_cos 14 3 3 (by norm_num) (by norm_num) (by rw [tot14]) c
  simpa using this (by exact_mod_cast h)

#print axioms li_sin11
#print axioms li_sin14


/-! ### Lemma 6: the cubic field `Q(sin (pi/14))` and the even-angle area equations -/

theorem sin14_pos : 0 < Real.sin (Real.pi / 14) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

/-- `a = sin (pi/14)` is a root of `8x^3 - 4x^2 - 4x + 1` (it equals `cos (3 pi/7)`). -/
theorem sin14_cubic : 8 * Real.sin (Real.pi / 14) ^ 3 - 4 * Real.sin (Real.pi / 14) ^ 2 - 4 * Real.sin (Real.pi / 14) + 1 = 0 := by
  rw [sin_eq_cos_14]
  set θ : ℝ := 2 * Real.pi * 3 / 14 with hθ
  set u := Real.cos θ with hu
  have h4 : Real.cos (2 * (2 * θ)) = Real.cos (2 * Real.pi / 7) := by
    rw [show 2 * (2 * θ) = 2 * Real.pi - 2 * Real.pi / 7 by rw [hθ]; ring, Real.cos_two_pi_sub]
  have h3 : Real.cos (3 * θ) = - Real.cos (2 * Real.pi / 7) := by
    rw [show 3 * θ = 2 * Real.pi / 7 + Real.pi by rw [hθ]; ring, Real.cos_add_pi]
  rw [Real.cos_two_mul, Real.cos_two_mul] at h4
  rw [Real.cos_three_mul] at h3
  have hpos : 0 < u + 1 := by
    have : 0 < u := Real.cos_pos_of_mem_Ioo ⟨by rw [hθ]; linarith [Real.pi_pos], by rw [hθ]; linarith [Real.pi_pos]⟩
    linarith
  have hprod : (u + 1) * (8 * u ^ 3 - 4 * u ^ 2 - 4 * u + 1) = 0 := by
    rw [← hu] at h4 h3
    nlinarith [h4, h3]
  rcases mul_eq_zero.mp hprod with h | h
  · linarith
  · exact h

/-- `sin (9 pi/14) = 1 - 2 a^2`. -/
theorem sin9_14 : Real.sin (9 * Real.pi / 14) = 1 - 2 * Real.sin (Real.pi / 14) ^ 2 := by
  have h1 : Real.sin (9 * Real.pi / 14) = Real.cos (Real.pi / 7) := by
    rw [← Real.cos_pi_div_two_sub, show Real.pi / 2 - 9 * Real.pi / 14 = -(Real.pi / 7) by ring, Real.cos_neg]
  rw [h1, show Real.pi / 7 = 2 * (Real.pi / 14) by ring, Real.cos_two_mul]
  have := Real.sin_sq_add_cos_sq (Real.pi / 14)
  nlinarith

/-- **TT-II Lemma 6, case `J = 4` (angle `beta` of ABC), the area equation `N a c = (p a + r c)(m a + l c)`**: in `Q(sin pi/14)` it
holds iff `l r = 0`, `m p = 0`, `N = l p + m r`.  It is NOT impossible (N=1, p=0, r=1, m=1, l=0 is the tile itself): the printed
claim "coefficient of zeta^2 is N, contradiction" is a computational slip. -/
theorem l6_J4 (N p r m l : ℕ) (hE : (N : ℝ) * Real.sin (Real.pi / 14) * Real.sin (9 * Real.pi / 14) =
    (p * Real.sin (Real.pi / 14) + r * Real.sin (9 * Real.pi / 14)) * (m * Real.sin (Real.pi / 14) + l * Real.sin (9 * Real.pi / 14))) :
    l * r = 0 ∧ m * p = 0 ∧ N = l * p + m * r := by
  have hc := sin9_14
  have hq := sin14_cubic
  set a := Real.sin (Real.pi / 14) with ha
  rw [hc] at hE
  have key : ∑ k : Fin 3, (((![(N:ℚ)/4 - l*p/4 - 3*l*r/4 - m*r/4, -(l:ℚ)*r/2, -(N:ℚ) + l*p + l*r - m*p + m*r] : Fin 3 → ℚ) k : ℚ) : ℝ) * a ^ (k : ℕ) = 0 := by
    simp only [Fin.sum_univ_three]
    simp
    linear_combination hE - (-(N:ℝ)/4 - a*l*r/2 + l*p/4 - l*r/4 + m*r/4) * hq
  have := li_sin14 _ key
  have e0 := this 0
  have e1 := this 1
  have e2 := this 2
  simp at e0 e1 e2
  have h1 : (l:ℚ) * r = 0 := by rcases e1 with h | h <;> simp [h]
  have h2 : (m:ℚ) * p = 0 := by nlinarith
  have h3 : (N:ℚ) = l * p + m * r := by nlinarith
  refine ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩

/-- **TT-II Lemma 6, case `J = 2` (angle `2 alpha`; `sin 2 alpha = sin (pi/7)`, `b = 2 c sin 2 alpha`)**: the area equation
`2 N a c^2 = (p a + r c)(m a + l c)` is impossible for `N > 0` (as printed). -/
theorem l6_J2 (N p r m l : ℕ) (hN : 0 < N) (hE : 2 * (N : ℝ) * Real.sin (Real.pi / 14) * Real.sin (9 * Real.pi / 14) ^ 2 =
    (p * Real.sin (Real.pi / 14) + r * Real.sin (9 * Real.pi / 14)) * (m * Real.sin (Real.pi / 14) + l * Real.sin (9 * Real.pi / 14))) :
    False := by
  have hc := sin9_14
  have hq := sin14_cubic
  set a := Real.sin (Real.pi / 14) with ha
  rw [hc] at hE
  have key : ∑ k : Fin 3, (((![(N:ℚ)/4 - l*p/4 - 3*l*r/4 - m*r/4, ((N:ℚ) - l*r)/2, (l:ℚ)*p + l*r - m*p + m*r] : Fin 3 → ℚ) k : ℚ) : ℝ) * a ^ (k : ℕ) = 0 := by
    simp only [Fin.sum_univ_three]
    simp
    linear_combination hE - ((N:ℝ)*a^2 - N/4 + a*(N/2 - l*r/2) + l*p/4 - l*r/4 + m*r/4) * hq
  have := li_sin14 _ key
  have e0 := this 0
  have e1 := this 1
  have e2 := this 2
  simp at e0 e1 e2
  have hN' : (0:ℚ) < N := by exact_mod_cast hN
  have p1 : (0:ℚ) ≤ l * p := by positivity
  have p2 : (0:ℚ) ≤ l * r := by positivity
  have p3 : (0:ℚ) ≤ m * r := by positivity
  nlinarith

#print axioms l6_J4
#print axioms l6_J2


/-! ### Lemma 6, the sigma sign step (odd/even `J`): the printed dichotomy is wrong for odd `J` -/

/-- Even `J` (sign `+`): `U V = U^sigma V^sigma` with `U = X + q b`, `V = Y + n b`, `X, Y, q, n, b >= 0`, `b > 0`
gives `X n = 0` and `q Y = 0`.  In particular if `U, V` both contain `a`/`c` edges (`X, Y > 0`) then `q = n = 0`: printed claim OK. -/
theorem sign_even {X Y q n b : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hq : 0 ≤ q) (hn : 0 ≤ n) (hb : 0 < b)
    (h : (X + q * b) * (Y + n * b) = (X - q * b) * (Y - n * b)) : X * n = 0 ∧ q * Y = 0 := by
  have h2 : b * (X * n + q * Y) = 0 := by linarith
  have h3 : X * n + q * Y = 0 := by
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h hb.ne'
    · exact h
  have a1 : 0 ≤ X * n := mul_nonneg hX hn
  have a2 : 0 ≤ q * Y := mul_nonneg hq hY
  exact ⟨by linarith, by linarith⟩

/-- Odd `J` (sign `-`): `U V = - U^sigma V^sigma` gives `X Y = 0` and `q n = 0`.  The printed text claims
"`p = r = m = l = 0`" (both sides pure `b`); that is FALSE: see `sign_odd_counterexample`. -/
theorem sign_odd {X Y q n b : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hq : 0 ≤ q) (hn : 0 ≤ n) (hb : 0 < b)
    (h : (X + q * b) * (Y + n * b) = -((X - q * b) * (Y - n * b))) : X * Y = 0 ∧ q * n = 0 := by
  have h2 : X * Y + q * n * b ^ 2 = 0 := by nlinarith
  have a1 : 0 ≤ X * Y := mul_nonneg hX hY
  have a2 : 0 ≤ q * n * b ^ 2 := by positivity
  have h3 : q * n * b ^ 2 = 0 := by linarith
  refine ⟨by linarith, ?_⟩
  rcases mul_eq_zero.mp h3 with h | h
  · exact h
  · exact absurd h (by positivity)

/-- The printed odd-`J` conclusion fails: `U = b` (one `b` edge), `V = c` (one `c` edge) satisfy the sign identity with `J` odd
(this is the tile itself, `N = 1`, angle `alpha` between sides `b` and `c`) yet `V` is not pure `b`. -/
theorem sign_odd_counterexample (b c : ℝ) (hb : 0 < b) (hc : 0 < c) :
    (0 + 1 * b) * (c + 0 * b) = -((0 - 1 * b) * (c - 0 * b)) ∧ c ≠ 0 := ⟨by ring, hc.ne'⟩

#print axioms sign_odd


/-! ### Lemma 5: the field `Q(sin (pi/11))`, degree 10 -/

theorem sin3_poly : Real.sin (3 * Real.pi / 11) = 3 * Real.sin (Real.pi / 11) - 4 * Real.sin (Real.pi / 11) ^ 3 := by
  rw [show 3 * Real.pi / 11 = 3 * (Real.pi / 11) by ring, Real.sin_three_mul]

/-- `sin 7x` as a polynomial in `sin x`. -/
theorem sin_seven (x : ℝ) : Real.sin (7 * x) = -64 * Real.sin x ^ 7 + 112 * Real.sin x ^ 5 - 56 * Real.sin x ^ 3 + 7 * Real.sin x := by
  have h7 : Real.sin (7 * x) = Real.sin (4 * x) * Real.cos (3 * x) + Real.cos (4 * x) * Real.sin (3 * x) := by
    rw [← Real.sin_add]; ring_nf
  have h4s : Real.sin (4 * x) = 2 * (2 * Real.sin x * Real.cos x) * (2 * Real.cos x ^ 2 - 1) := by
    rw [show 4 * x = 2 * (2 * x) by ring, Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul]
  have h4c : Real.cos (4 * x) = 2 * (2 * Real.cos x ^ 2 - 1) ^ 2 - 1 := by
    rw [show 4 * x = 2 * (2 * x) by ring, Real.cos_two_mul, Real.cos_two_mul]
  have h3c : Real.cos (3 * x) = 4 * Real.cos x ^ 3 - 3 * Real.cos x := Real.cos_three_mul x
  have h3s : Real.sin (3 * x) = 3 * Real.sin x - 4 * Real.sin x ^ 3 := Real.sin_three_mul x
  have hcx : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by linarith [Real.sin_sq_add_cos_sq x]
  rw [h7, h4s, h4c, h3c, h3s]
  linear_combination (32 * Real.cos x ^ 4 * Real.sin x + Real.cos x ^ 2 * (-64 * Real.sin x ^ 3 + 16 * Real.sin x) + 64 * Real.sin x ^ 5 - 48 * Real.sin x ^ 3 + 4 * Real.sin x) * hcx

theorem sin7_11 : Real.sin (7 * Real.pi / 11) = -64 * Real.sin (Real.pi / 11) ^ 7 + 112 * Real.sin (Real.pi / 11) ^ 5
    - 56 * Real.sin (Real.pi / 11) ^ 3 + 7 * Real.sin (Real.pi / 11) := by
  rw [show 7 * Real.pi / 11 = 7 * (Real.pi / 11) by ring, sin_seven]

/-- `t = 2 cos (2 pi/11)` is a root of `t^5 + t^4 - 4 t^3 - 3 t^2 + 3 t + 1` (cyclotomic `Phi_11`). -/
theorem quintic11 : (2 * Real.cos (2 * Real.pi / 11)) ^ 5 + (2 * Real.cos (2 * Real.pi / 11)) ^ 4 - 4 * (2 * Real.cos (2 * Real.pi / 11)) ^ 3
    - 3 * (2 * Real.cos (2 * Real.pi / 11)) ^ 2 + 3 * (2 * Real.cos (2 * Real.pi / 11)) + 1 = 0 := by
  have hω := Complex.isPrimitiveRoot_exp_of_coprime 1 11 (by norm_num) (by norm_num)
  set x : ℝ := 2 * Real.pi / 11 with hx
  have he : Complex.exp (2 * ↑Real.pi * Complex.I * (↑(1:ℕ) / ↑(11:ℕ))) = Complex.exp (↑x * Complex.I) := by
    congr 1; rw [hx]; push_cast; ring
  rw [he] at hω
  set ω := Complex.exp (↑x * Complex.I) with hωdef
  have ht : ω + ω⁻¹ = 2 * (Real.cos x : ℂ) := by
    rw [hωdef, ← Complex.exp_neg, Complex.ofReal_cos, Complex.cos]
    rw [show Complex.exp (-(↑x * Complex.I)) = Complex.exp (-(↑x) * Complex.I) by congr 1; ring]
    ring
  have hsum := hω.geom_sum_eq_zero (by norm_num)
  have hω0 : ω ≠ 0 := hω.ne_zero (by norm_num)
  have h11 : ω ^ 11 = 1 := hω.pow_eq_one
  have hC : (2 * (Real.cos x : ℂ)) ^ 5 + (2 * (Real.cos x : ℂ)) ^ 4 - 4 * (2 * (Real.cos x : ℂ)) ^ 3
      - 3 * (2 * (Real.cos x : ℂ)) ^ 2 + 3 * (2 * (Real.cos x : ℂ)) + 1 = 0 := by
    rw [← ht]
    have : ((ω + ω⁻¹) ^ 5 + (ω + ω⁻¹) ^ 4 - 4 * (ω + ω⁻¹) ^ 3 - 3 * (ω + ω⁻¹) ^ 2 + 3 * (ω + ω⁻¹) + 1) * ω ^ 5 =
        ∑ i ∈ Finset.range 11, ω ^ i := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      field_simp
      ring
    rw [hsum] at this
    exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero _ hω0)
  exact_mod_cast hC

/-- `a = sin (pi/11)` is a root of `-1024 a^10 + 2816 a^8 - 2816 a^6 + 1232 a^4 - 220 a^2 + 11` (degree 10, as printed). -/
theorem G11 : -1024 * Real.sin (Real.pi / 11) ^ 10 + 2816 * Real.sin (Real.pi / 11) ^ 8 - 2816 * Real.sin (Real.pi / 11) ^ 6
    + 1232 * Real.sin (Real.pi / 11) ^ 4 - 220 * Real.sin (Real.pi / 11) ^ 2 + 11 = 0 := by
  have hq := quintic11
  have hcos : Real.cos (2 * Real.pi / 11) = 1 - 2 * Real.sin (Real.pi / 11) ^ 2 := by
    rw [show 2 * Real.pi / 11 = 2 * (Real.pi / 11) by ring, Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi / 11)]
  rw [hcos] at hq
  linear_combination hq


/-- TT-II Lemma 5, algebraic core, area equation `N a b = U V` with `a = sin(pi/11)`, `b = sin(3pi/11)`, `c = sin(7pi/11)`,
`U = p a + q b + r c`, `V = m a + n b + l c` (naturals).  The product pattern below is what the printed proof extracts by comparing
coefficients; the geometric finish of the printed proof is NOT formalized. -/
theorem l5_core_gamma (N p q r m n l : ℕ)
    (hE : (N:ℝ) * Real.sin (Real.pi / 11) * Real.sin (3 * Real.pi / 11) =
      (p * Real.sin (Real.pi / 11) + q * Real.sin (3 * Real.pi / 11) + r * Real.sin (7 * Real.pi / 11)) *
      (m * Real.sin (Real.pi / 11) + n * Real.sin (3 * Real.pi / 11) + l * Real.sin (7 * Real.pi / 11))) :
    l * q = 0 ∧ n * r = 0 ∧ l * p = 0 ∧ l * r = 0 ∧ m * r = 0 ∧ n * q = 0 ∧ m * p = 0 ∧ N = m * q + n * p := by
  have hb := sin3_poly
  have hc := sin7_11
  have hG := G11
  set a := Real.sin (Real.pi / 11) with ha
  rw [hb, hc] at hE
  have key : ∑ k : Fin 10, (((![-11*(l:ℚ)*(q:ℚ)/4 - 11*(n:ℚ)*(r:ℚ)/4, 0, 3*(N:ℚ) - 7*(l:ℚ)*(p:ℚ) + 34*(l:ℚ)*(q:ℚ) - 16*(l:ℚ)*(r:ℚ) - (m:ℚ)*(p:ℚ) - 3*(m:ℚ)*(q:ℚ) - 7*(m:ℚ)*(r:ℚ) - 3*(n:ℚ)*(p:ℚ) - 9*(n:ℚ)*(q:ℚ) + 34*(n:ℚ)*(r:ℚ), 0, -4*(N:ℚ) + 56*(l:ℚ)*(p:ℚ) - 112*(l:ℚ)*(q:ℚ) + 80*(l:ℚ)*(r:ℚ) + 4*(m:ℚ)*(q:ℚ) + 56*(m:ℚ)*(r:ℚ) + 4*(n:ℚ)*(p:ℚ) + 24*(n:ℚ)*(q:ℚ) - 112*(n:ℚ)*(r:ℚ), 0, -112*(l:ℚ)*(p:ℚ) + 144*(l:ℚ)*(q:ℚ) - 128*(l:ℚ)*(r:ℚ) - 112*(m:ℚ)*(r:ℚ) - 16*(n:ℚ)*(q:ℚ) + 144*(n:ℚ)*(r:ℚ), 0, 64*(l:ℚ)*(p:ℚ) - 64*(l:ℚ)*(q:ℚ) + 64*(l:ℚ)*(r:ℚ) + 64*(m:ℚ)*(r:ℚ) - 64*(n:ℚ)*(r:ℚ), 0] : Fin 10 → ℚ) k : ℚ) : ℝ) * a ^ (k : ℕ) = 0 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp
    linear_combination hE - (4*a^4*(l:ℝ)*(r:ℝ) - 3*a^2*(l:ℝ)*(r:ℝ) + (l:ℝ)*(q:ℝ)/4 + (n:ℝ)*(r:ℝ)/4) * hG
  have := li_sin11 _ key
  have e0 : -11*(l:ℚ)*(q:ℚ)/4 - 11*(n:ℚ)*(r:ℚ)/4 = 0 := this 0
  have e2 : 3*(N:ℚ) - 7*(l:ℚ)*(p:ℚ) + 34*(l:ℚ)*(q:ℚ) - 16*(l:ℚ)*(r:ℚ) - (m:ℚ)*(p:ℚ) - 3*(m:ℚ)*(q:ℚ) - 7*(m:ℚ)*(r:ℚ) - 3*(n:ℚ)*(p:ℚ) - 9*(n:ℚ)*(q:ℚ) + 34*(n:ℚ)*(r:ℚ) = 0 := this 2
  have e4 : -4*(N:ℚ) + 56*(l:ℚ)*(p:ℚ) - 112*(l:ℚ)*(q:ℚ) + 80*(l:ℚ)*(r:ℚ) + 4*(m:ℚ)*(q:ℚ) + 56*(m:ℚ)*(r:ℚ) + 4*(n:ℚ)*(p:ℚ) + 24*(n:ℚ)*(q:ℚ) - 112*(n:ℚ)*(r:ℚ) = 0 := this 4
  have e6 : -112*(l:ℚ)*(p:ℚ) + 144*(l:ℚ)*(q:ℚ) - 128*(l:ℚ)*(r:ℚ) - 112*(m:ℚ)*(r:ℚ) - 16*(n:ℚ)*(q:ℚ) + 144*(n:ℚ)*(r:ℚ) = 0 := this 6
  have e8 : 64*(l:ℚ)*(p:ℚ) - 64*(l:ℚ)*(q:ℚ) + 64*(l:ℚ)*(r:ℚ) + 64*(m:ℚ)*(r:ℚ) - 64*(n:ℚ)*(r:ℚ) = 0 := this 8
  have n1 : (0:ℚ) ≤ l * q := by positivity
  have n2 : (0:ℚ) ≤ n * r := by positivity
  have n3 : (0:ℚ) ≤ l * p := by positivity
  have n4 : (0:ℚ) ≤ l * r := by positivity
  have n5 : (0:ℚ) ≤ m * r := by positivity
  have n6 : (0:ℚ) ≤ n * q := by positivity
  have n7 : (0:ℚ) ≤ m * p := by positivity
  have n8 : (0:ℚ) ≤ m * q := by positivity
  have n9 : (0:ℚ) ≤ n * p := by positivity
  have z : ∀ x y : ℕ, ((x:ℚ) * y = 0) → x * y = 0 := fun x y h => by exact_mod_cast h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply z; linarith
  · apply z; linarith
  · apply z; linarith
  · apply z; linarith
  · apply z; linarith
  · apply z; linarith
  · apply z; linarith
  · have h : (N:ℚ) = (m:ℚ) * q + n * p := by linarith
    exact_mod_cast h

#print axioms l5_core_gamma


/-- TT-II Lemma 5, algebraic core, area equation `N b c = U V` with `a = sin(pi/11)`, `b = sin(3pi/11)`, `c = sin(7pi/11)`,
`U = p a + q b + r c`, `V = m a + n b + l c` (naturals).  The product pattern below is what the printed proof extracts by comparing
coefficients; the geometric finish of the printed proof is NOT formalized. -/
theorem l5_core_alpha (N p q r m n l : ℕ)
    (hE : (N:ℝ) * Real.sin (3 * Real.pi / 11) * Real.sin (7 * Real.pi / 11) =
      (p * Real.sin (Real.pi / 11) + q * Real.sin (3 * Real.pi / 11) + r * Real.sin (7 * Real.pi / 11)) *
      (m * Real.sin (Real.pi / 11) + n * Real.sin (3 * Real.pi / 11) + l * Real.sin (7 * Real.pi / 11))) :
    l * p = 0 ∧ l * r = 0 ∧ m * r = 0 ∧ n * q = 0 ∧ m * q = 0 ∧ n * p = 0 ∧ m * p = 0 ∧ N = l * q + n * r := by
  have hb := sin3_poly
  have hc := sin7_11
  have hG := G11
  set a := Real.sin (Real.pi / 11) with ha
  rw [hb, hc] at hE
  have key : ∑ k : Fin 10, (((![11*(N:ℚ)/4 - 11*(l:ℚ)*(q:ℚ)/4 - 11*(n:ℚ)*(r:ℚ)/4, 0, -34*(N:ℚ) - 7*(l:ℚ)*(p:ℚ) + 34*(l:ℚ)*(q:ℚ) - 16*(l:ℚ)*(r:ℚ) - (m:ℚ)*(p:ℚ) - 3*(m:ℚ)*(q:ℚ) - 7*(m:ℚ)*(r:ℚ) - 3*(n:ℚ)*(p:ℚ) - 9*(n:ℚ)*(q:ℚ) + 34*(n:ℚ)*(r:ℚ), 0, 112*(N:ℚ) + 56*(l:ℚ)*(p:ℚ) - 112*(l:ℚ)*(q:ℚ) + 80*(l:ℚ)*(r:ℚ) + 4*(m:ℚ)*(q:ℚ) + 56*(m:ℚ)*(r:ℚ) + 4*(n:ℚ)*(p:ℚ) + 24*(n:ℚ)*(q:ℚ) - 112*(n:ℚ)*(r:ℚ), 0, -144*(N:ℚ) - 112*(l:ℚ)*(p:ℚ) + 144*(l:ℚ)*(q:ℚ) - 128*(l:ℚ)*(r:ℚ) - 112*(m:ℚ)*(r:ℚ) - 16*(n:ℚ)*(q:ℚ) + 144*(n:ℚ)*(r:ℚ), 0, 64*(N:ℚ) + 64*(l:ℚ)*(p:ℚ) - 64*(l:ℚ)*(q:ℚ) + 64*(l:ℚ)*(r:ℚ) + 64*(m:ℚ)*(r:ℚ) - 64*(n:ℚ)*(r:ℚ), 0] : Fin 10 → ℚ) k : ℚ) : ℝ) * a ^ (k : ℕ) = 0 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp
    linear_combination hE - (-(N:ℝ)/4 + 4*a^4*(l:ℝ)*(r:ℝ) - 3*a^2*(l:ℝ)*(r:ℝ) + (l:ℝ)*(q:ℝ)/4 + (n:ℝ)*(r:ℝ)/4) * hG
  have := li_sin11 _ key
  have e0 : 11*(N:ℚ)/4 - 11*(l:ℚ)*(q:ℚ)/4 - 11*(n:ℚ)*(r:ℚ)/4 = 0 := this 0
  have e2 : -34*(N:ℚ) - 7*(l:ℚ)*(p:ℚ) + 34*(l:ℚ)*(q:ℚ) - 16*(l:ℚ)*(r:ℚ) - (m:ℚ)*(p:ℚ) - 3*(m:ℚ)*(q:ℚ) - 7*(m:ℚ)*(r:ℚ) - 3*(n:ℚ)*(p:ℚ) - 9*(n:ℚ)*(q:ℚ) + 34*(n:ℚ)*(r:ℚ) = 0 := this 2
  have e4 : 112*(N:ℚ) + 56*(l:ℚ)*(p:ℚ) - 112*(l:ℚ)*(q:ℚ) + 80*(l:ℚ)*(r:ℚ) + 4*(m:ℚ)*(q:ℚ) + 56*(m:ℚ)*(r:ℚ) + 4*(n:ℚ)*(p:ℚ) + 24*(n:ℚ)*(q:ℚ) - 112*(n:ℚ)*(r:ℚ) = 0 := this 4
  have e6 : -144*(N:ℚ) - 112*(l:ℚ)*(p:ℚ) + 144*(l:ℚ)*(q:ℚ) - 128*(l:ℚ)*(r:ℚ) - 112*(m:ℚ)*(r:ℚ) - 16*(n:ℚ)*(q:ℚ) + 144*(n:ℚ)*(r:ℚ) = 0 := this 6
  have e8 : 64*(N:ℚ) + 64*(l:ℚ)*(p:ℚ) - 64*(l:ℚ)*(q:ℚ) + 64*(l:ℚ)*(r:ℚ) + 64*(m:ℚ)*(r:ℚ) - 64*(n:ℚ)*(r:ℚ) = 0 := this 8
  have n1 : (0:ℚ) ≤ l * q := by positivity
  have n2 : (0:ℚ) ≤ n * r := by positivity
  have n3 : (0:ℚ) ≤ l * p := by positivity
  have n4 : (0:ℚ) ≤ l * r := by positivity
  have n5 : (0:ℚ) ≤ m * r := by positivity
  have n6 : (0:ℚ) ≤ n * q := by positivity
  have n7 : (0:ℚ) ≤ m * p := by positivity
  have n8 : (0:ℚ) ≤ m * q := by positivity
  have n9 : (0:ℚ) ≤ n * p := by positivity
  have z : ∀ x y : ℕ, ((x:ℚ) * y = 0) → x * y = 0 := fun x y h => by exact_mod_cast h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply z; linarith
  · apply z; linarith
  · apply z; linarith
  · apply z; linarith
  · apply z; linarith
  · apply z; linarith
  · apply z; linarith
  · have h : (N:ℚ) = (l:ℚ) * q + n * r := by linarith
    exact_mod_cast h

#print axioms l5_core_alpha


/-- TT-II Lemma 5, algebraic core, area equation `N a c = U V` with `a = sin(pi/11)`, `b = sin(3pi/11)`, `c = sin(7pi/11)`,
`U = p a + q b + r c`, `V = m a + n b + l c` (naturals).  The product pattern below is what the printed proof extracts by comparing
coefficients; the geometric finish of the printed proof is NOT formalized. -/
theorem l5_core_beta (N p q r m n l : ℕ)
    (hE : (N:ℝ) * Real.sin (Real.pi / 11) * Real.sin (7 * Real.pi / 11) =
      (p * Real.sin (Real.pi / 11) + q * Real.sin (3 * Real.pi / 11) + r * Real.sin (7 * Real.pi / 11)) *
      (m * Real.sin (Real.pi / 11) + n * Real.sin (3 * Real.pi / 11) + l * Real.sin (7 * Real.pi / 11))) :
    l * q = 0 ∧ n * r = 0 ∧ l * r = 0 ∧ n * q = 0 ∧ m * q = 0 ∧ n * p = 0 ∧ m * p = 0 ∧ N = l * p + m * r := by
  have hb := sin3_poly
  have hc := sin7_11
  have hG := G11
  set a := Real.sin (Real.pi / 11) with ha
  rw [hb, hc] at hE
  have key : ∑ k : Fin 10, (((![-11*(l:ℚ)*(q:ℚ)/4 - 11*(n:ℚ)*(r:ℚ)/4, 0, 7*(N:ℚ) - 7*(l:ℚ)*(p:ℚ) + 34*(l:ℚ)*(q:ℚ) - 16*(l:ℚ)*(r:ℚ) - (m:ℚ)*(p:ℚ) - 3*(m:ℚ)*(q:ℚ) - 7*(m:ℚ)*(r:ℚ) - 3*(n:ℚ)*(p:ℚ) - 9*(n:ℚ)*(q:ℚ) + 34*(n:ℚ)*(r:ℚ), 0, -56*(N:ℚ) + 56*(l:ℚ)*(p:ℚ) - 112*(l:ℚ)*(q:ℚ) + 80*(l:ℚ)*(r:ℚ) + 4*(m:ℚ)*(q:ℚ) + 56*(m:ℚ)*(r:ℚ) + 4*(n:ℚ)*(p:ℚ) + 24*(n:ℚ)*(q:ℚ) - 112*(n:ℚ)*(r:ℚ), 0, 112*(N:ℚ) - 112*(l:ℚ)*(p:ℚ) + 144*(l:ℚ)*(q:ℚ) - 128*(l:ℚ)*(r:ℚ) - 112*(m:ℚ)*(r:ℚ) - 16*(n:ℚ)*(q:ℚ) + 144*(n:ℚ)*(r:ℚ), 0, -64*(N:ℚ) + 64*(l:ℚ)*(p:ℚ) - 64*(l:ℚ)*(q:ℚ) + 64*(l:ℚ)*(r:ℚ) + 64*(m:ℚ)*(r:ℚ) - 64*(n:ℚ)*(r:ℚ), 0] : Fin 10 → ℚ) k : ℚ) : ℝ) * a ^ (k : ℕ) = 0 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp
    linear_combination hE - (4*a^4*(l:ℝ)*(r:ℝ) - 3*a^2*(l:ℝ)*(r:ℝ) + (l:ℝ)*(q:ℝ)/4 + (n:ℝ)*(r:ℝ)/4) * hG
  have := li_sin11 _ key
  have e0 : -11*(l:ℚ)*(q:ℚ)/4 - 11*(n:ℚ)*(r:ℚ)/4 = 0 := this 0
  have e2 : 7*(N:ℚ) - 7*(l:ℚ)*(p:ℚ) + 34*(l:ℚ)*(q:ℚ) - 16*(l:ℚ)*(r:ℚ) - (m:ℚ)*(p:ℚ) - 3*(m:ℚ)*(q:ℚ) - 7*(m:ℚ)*(r:ℚ) - 3*(n:ℚ)*(p:ℚ) - 9*(n:ℚ)*(q:ℚ) + 34*(n:ℚ)*(r:ℚ) = 0 := this 2
  have e4 : -56*(N:ℚ) + 56*(l:ℚ)*(p:ℚ) - 112*(l:ℚ)*(q:ℚ) + 80*(l:ℚ)*(r:ℚ) + 4*(m:ℚ)*(q:ℚ) + 56*(m:ℚ)*(r:ℚ) + 4*(n:ℚ)*(p:ℚ) + 24*(n:ℚ)*(q:ℚ) - 112*(n:ℚ)*(r:ℚ) = 0 := this 4
  have e6 : 112*(N:ℚ) - 112*(l:ℚ)*(p:ℚ) + 144*(l:ℚ)*(q:ℚ) - 128*(l:ℚ)*(r:ℚ) - 112*(m:ℚ)*(r:ℚ) - 16*(n:ℚ)*(q:ℚ) + 144*(n:ℚ)*(r:ℚ) = 0 := this 6
  have e8 : -64*(N:ℚ) + 64*(l:ℚ)*(p:ℚ) - 64*(l:ℚ)*(q:ℚ) + 64*(l:ℚ)*(r:ℚ) + 64*(m:ℚ)*(r:ℚ) - 64*(n:ℚ)*(r:ℚ) = 0 := this 8
  have n1 : (0:ℚ) ≤ l * q := by positivity
  have n2 : (0:ℚ) ≤ n * r := by positivity
  have n3 : (0:ℚ) ≤ l * p := by positivity
  have n4 : (0:ℚ) ≤ l * r := by positivity
  have n5 : (0:ℚ) ≤ m * r := by positivity
  have n6 : (0:ℚ) ≤ n * q := by positivity
  have n7 : (0:ℚ) ≤ m * p := by positivity
  have n8 : (0:ℚ) ≤ m * q := by positivity
  have n9 : (0:ℚ) ≤ n * p := by positivity
  have z : ∀ x y : ℕ, ((x:ℚ) * y = 0) → x * y = 0 := fun x y h => by exact_mod_cast h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply z; linarith
  · apply z; linarith
  · apply z; linarith
  · apply z; linarith
  · apply z; linarith
  · apply z; linarith
  · apply z; linarith
  · have h : (N:ℚ) = (l:ℚ) * p + m * r := by linarith
    exact_mod_cast h

#print axioms l5_core_beta

end Erdos634.Draft.BeesonOther1206H2
