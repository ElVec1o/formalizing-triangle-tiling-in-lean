import Mathlib
import Erdos634.Draft.BeesonMap18e
import Erdos634.Draft.BeesonIsoArith
import Erdos634.Draft.BeesonRow4B
import Erdos634.Draft.FluxPaper

/-!
# Beeson map, batch 19c: R-C8 (arithmetic leg), Z-L5.1, T-C2, T-T19, I-L12.9

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4 Cor. 2, Thm 19; arXiv 1206.1974 v7 Lemma 12.9), Beeson-Rosu
(arXiv 2607.23453 Cor. 8, Lemma 28), Beeson-Zhang (arXiv 2604.01314 Lemma 5.1), Laczkovich (DCG 48 (2012), the invariant Phi),
Paliy, Zhang.  Formalization debt, not progress on the /goal outcomes.

* `cor8_arith` (R-C8, arithmetic leg only): a prime `N > 3`, `N = 3 mod 4` is not `M^2`, `2 M^2`, `3 M^2`, `6 M^2`, nor a sum of
  two squares.  The geometric legs of Beeson-Rosu Cor. 8 (Table 3, Laczkovich; Thms 7.8, 11.7 of Beeson I) are NOT here.
* `phi_parallelogram`, `phi_kite` (Z-L5.1): the printed computation of Beeson-Zhang Lemma 5.1 for the invariant `Phi = f_alpha`
  (`fAlpha`): edge lengths `(b,a,b,a)` at directions `(th, th+pi/3, th-pi, th-2pi/3)` and `(b,a,a,b)` at
  `(th, th+pi/3, th+2pi/3+2 alpha, th+pi+2 alpha)` give `Phi = 0`.  NOT here: deriving those edge directions from the gluing of two tiles.
* `cor2_rank_two` (T-C2): if the tile is rational (the conclusion of Beeson Thm 9), `rank L = 2`; plus `dim span = 1`.
* `thm19_arith` (T-T19): from the tiling equation `N (m+k)^2 = M^2 (3k^2 - m^2)` (Beeson Thm 18, hypothesis), `m+k | M`,
  `N = j^2 (3k^2 - m^2)`, and `N` squarefree gives `|j| = 1`.  Witness `(m,k,N,M) = (1,2,11,3)`.
* `l12_9_arith` (I-L12.9): with `X, Y` integers and the area equations of Lemma 12.8, `2b+a | N`, `Nb/(2b+a) = m^2`, `X = mc`,
  `Y = m(2b+a)`.  Witness `(a,b,c) = (143,25,157)`, `N = 193`.
-/

namespace Erdos634.Draft.BeesonMap19c

open Erdos634.Geometry

/-! ## R-C8, arithmetic leg -/

private lemma sq_mod4 (x : ℕ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
  rcases Nat.even_or_odd x with ⟨k, hk⟩ | ⟨k, hk⟩ <;> subst hk <;> ring_nf <;> omega

theorem cor8_arith {N : ℕ} (hN : N.Prime) (h3 : 3 < N) (h4 : N % 4 = 3) :
    (¬ ∃ M : ℕ, N = M ^ 2) ∧ (¬ ∃ M : ℕ, N = 2 * M ^ 2) ∧ (¬ ∃ M : ℕ, N = 3 * M ^ 2) ∧
      (¬ ∃ M : ℕ, N = 6 * M ^ 2) ∧ (¬ ∃ A B : ℕ, N = A ^ 2 + B ^ 2) := by
  have hodd : N % 2 = 1 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨M, hM⟩
    have : M ∣ N := ⟨M, by rw [hM]; ring⟩
    rcases (Nat.dvd_prime hN).mp this with h | h
    · subst h; omega
    · subst h; nlinarith
  · rintro ⟨M, hM⟩; omega
  · rintro ⟨M, hM⟩
    have : 3 ∣ N := ⟨M ^ 2, hM⟩
    rcases (Nat.dvd_prime hN).mp this with h | h <;> omega
  · rintro ⟨M, hM⟩; omega
  · rintro ⟨A, B, hAB⟩
    have := sq_mod4 A; have := sq_mod4 B; omega

/-- witness for the hypotheses of `cor8_arith`: `N = 7`. -/
theorem cor8_arith_wit : (Nat.Prime 7 ∧ 3 < 7 ∧ 7 % 4 = 3) := by norm_num

/-! ## Z-L5.1: parallelograms and kites contribute `0` to `Phi` -/

theorem phi_shift (α : ℝ) (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (θ : Real.Angle) (j k : ℤ) (x : ℝ)
    (hx : x = (j : ℝ) * (Real.pi / 3) + (k : ℝ) * α) :
    (fAlpha α hα).val (θ + (x : Real.Angle)) = (if (j : ZMod 2) = 0 then 1 else -1) * (fAlpha α hα).val θ := by
  have hmem := GridChar.rankn_mem 3 (by norm_num) (by decide) α hα 0 0 j k
  have hx' : x = (j : ℝ) * (Real.pi / ((3 : ℕ) : ℝ)) + (k : ℝ) * α := by rw [hx]; push_cast; ring
  rw [(fAlpha α hα).val_add θ (by unfold fAlpha; rw [hx']; exact hmem)]
  congr 1
  unfold fAlpha
  rw [hx', GridChar.rankn_chi]
  simp

/-- **Beeson-Zhang Lemma 5.1, parallelogram**: edge lengths `b, a, b, a` at directions `th, th + pi/3, th - pi, th - 2pi/3`
(`P Q R S` with `/PQR = 2 pi/3`), so `Phi(PQRS) = b - a - b + a = 0`. -/
theorem phi_parallelogram (α : ℝ) (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (θ : Real.Angle) (a b : ℝ) :
    b * (fAlpha α hα).val θ + a * (fAlpha α hα).val (θ + ((Real.pi / 3 : ℝ) : Real.Angle))
      + b * (fAlpha α hα).val (θ + ((-Real.pi : ℝ) : Real.Angle))
      + a * (fAlpha α hα).val (θ + ((-(2 * Real.pi / 3) : ℝ) : Real.Angle)) = 0 := by
  have e1 : ((1 : ℤ) : ZMod 2) ≠ 0 := by decide
  have e2 : (((-3 : ℤ)) : ZMod 2) ≠ 0 := by decide
  have e3 : (((-2 : ℤ)) : ZMod 2) = 0 := by decide
  rw [phi_shift α hα θ 1 0 _ (by push_cast; ring), phi_shift α hα θ (-3) 0 _ (by push_cast; ring),
    phi_shift α hα θ (-2) 0 _ (by push_cast; ring), if_neg e1, if_neg e2, if_pos e3]
  ring

/-- **Beeson-Zhang Lemma 5.1, kite** (`/SPQ = 2 alpha`, `/PQR = 2 pi/3`): edge lengths `b, a, a, b` at directions
`th, th + pi/3, th + 2pi/3 + 2 alpha, th + pi + 2 alpha`, so `Phi = b - a + a - b = 0`. -/
theorem phi_kite (α : ℝ) (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (θ : Real.Angle) (a b : ℝ) :
    b * (fAlpha α hα).val θ + a * (fAlpha α hα).val (θ + ((Real.pi / 3 : ℝ) : Real.Angle))
      + a * (fAlpha α hα).val (θ + ((2 * Real.pi / 3 + 2 * α : ℝ) : Real.Angle))
      + b * (fAlpha α hα).val (θ + ((Real.pi + 2 * α : ℝ) : Real.Angle)) = 0 := by
  have e1 : ((1 : ℤ) : ZMod 2) ≠ 0 := by decide
  have e2 : (((2 : ℤ)) : ZMod 2) = 0 := by decide
  have e3 : (((3 : ℤ)) : ZMod 2) ≠ 0 := by decide
  rw [phi_shift α hα θ 1 0 _ (by push_cast; ring), phi_shift α hα θ 2 2 _ (by push_cast; ring),
    phi_shift α hα θ 3 2 _ (by push_cast; ring), if_neg e1, if_pos e2, if_neg e3]
  ring

/-- Non-vacuity of Z-L5.1: the hypothesis `alpha` irrational is satisfiable (`alpha = 1`, since `pi` is irrational), so the
two statements are about a genuine invariant. -/
theorem phi_wit : ∃ α : ℝ, ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi := by
  refine ⟨1, ?_⟩
  rintro ⟨r, hr⟩
  have hpi : Real.pi = ((r⁻¹ : ℚ) : ℝ) := by
    have hr0 : (r : ℝ) ≠ 0 := by
      intro h; rw [h] at hr; norm_num at hr
    push_cast
    field_simp
    linarith
  exact irrational_pi ⟨r⁻¹, hpi.symm⟩

/-! ## T-C2 -/

/-- **Beeson III, Corollary 2** (hypothesis: the conclusion of Thm 9, the tile is rational): `rank L = 2`, equivalently
`dim_Q span {a,b,c} = 1` (the printed "Za+Zb+Zc is infinite cyclic" is the rank-one statement). -/
theorem cor2_rank_two {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hrat : (∃ q : ℚ, a / c = q) ∧ (∃ r : ℚ, b / c = r) ∧ (∃ t : ℚ, a / b = t)) :
    Module.finrank ℤ (Erdos634.BeesonCol6.relLat a b c) = 2 ∧
      Module.finrank ℚ (Submodule.span ℚ ({a, b, c} : Set ℝ)) = 1 := by
  have h2 := (Erdos634.BeesonCol6.relLat_finrank_eq_two_iff_ratios ha hb hc).mpr hrat
  refine ⟨h2, ?_⟩
  have h3 := Erdos634.BeesonCol6.relLat_finrank a b c
  omega

/-- witness: the tile `(2,3,4)` (rational) satisfies the hypotheses. -/
theorem cor2_wit : Module.finrank ℤ (Erdos634.BeesonCol6.relLat (2 : ℝ) 3 4) = 2 := by
  refine (cor2_rank_two (by norm_num) (by norm_num) (by norm_num) ⟨⟨1/2, by norm_num⟩, ⟨3/4, by norm_num⟩,
    ⟨2/3, by norm_num⟩⟩).1

/-! ## T-T19 -/

theorem thm19_arith (N m k : ℕ) (M : ℤ) (hm : 0 < m) (hmk : m < k) (hcop : Nat.Coprime m k)
    (heq : (N : ℤ) * ((m : ℤ) + k) ^ 2 = M ^ 2 * (3 * (k : ℤ) ^ 2 - (m : ℤ) ^ 2)) :
    (((m + k : ℕ) : ℤ) ∣ M) ∧
      ∃ j : ℤ, (N : ℤ) = j ^ 2 * ((3 * k ^ 2 - m ^ 2 : ℕ) : ℤ) ∧ (Squarefree N → j.natAbs = 1) := by
  have hD : ((3 * k ^ 2 - m ^ 2 : ℕ) : ℤ) = 3 * (k : ℤ) ^ 2 - (m : ℤ) ^ 2 := by
    have : m ^ 2 ≤ 3 * k ^ 2 := by nlinarith
    push_cast [Nat.cast_sub this]; ring
  set g : ℤ := (m : ℤ) + k with hg
  set D : ℤ := 3 * (k : ℤ) ^ 2 - (m : ℤ) ^ 2 with hDdef
  have hgpos : 0 < g := by omega
  have hDpos : 0 < D := by nlinarith
  -- reduce by the gcd
  have hM0 : M = 0 → (g ∣ M ∧ ∃ j : ℤ, (N : ℤ) = j ^ 2 * ((3 * k ^ 2 - m ^ 2 : ℕ) : ℤ) ∧ (Squarefree N → j.natAbs = 1)) := by
    intro h0
    subst h0
    have : (N : ℤ) * g ^ 2 = 0 := by rw [heq]; ring
    have hN0 : N = 0 := by
      have : (N : ℤ) = 0 := by
        rcases mul_eq_zero.mp this with h | h
        · exact h
        · exact absurd h (by positivity)
      exact_mod_cast this
    refine ⟨dvd_zero _, 0, by simp [hN0], fun hsq => ?_⟩
    exact absurd hsq (by rw [hN0]; exact not_squarefree_zero)
  by_cases hM : M = 0
  · exact hM0 hM
  have hd : 0 < Int.gcd g M := Int.gcd_pos_of_ne_zero_right _ hM
  obtain ⟨d, g', M', hdpos, hcg, hgeq, hMeq⟩ := Int.exists_gcd_one' hd
  have hdd : (0 : ℤ) < d := by exact_mod_cast hdpos
  -- N g'^2 = M'^2 D
  have heq' : (N : ℤ) * g' ^ 2 = M' ^ 2 * D := by
    have h1 : (N : ℤ) * g ^ 2 = M ^ 2 * D := heq
    rw [hgeq, hMeq] at h1
    have h2 : ((d : ℤ) ^ 2) * ((N : ℤ) * g' ^ 2) = (d : ℤ) ^ 2 * (M' ^ 2 * D) := by linear_combination h1
    exact mul_left_cancel₀ (by positivity) h2
  have hcopZ : IsCoprime g' M' := Int.isCoprime_iff_gcd_eq_one.mpr hcg
  have hdvdD : g' ^ 2 ∣ D := by
    have h1 : g' ^ 2 ∣ M' ^ 2 * D := ⟨N, by rw [← heq']; ring⟩
    exact (hcopZ.pow (m := 2) (n := 2)).dvd_of_dvd_mul_left h1
  -- g' | g, coprime to k
  have hg'g : g' ∣ g := ⟨d, hgeq⟩
  have hcopgk : IsCoprime g (k : ℤ) := by
    have h1 : Nat.Coprime (m + k) k := Nat.coprime_add_self_left.mpr hcop
    have h2 := Nat.isCoprime_iff_coprime.mpr h1
    simpa [hg] using h2
  have hcopg'k : IsCoprime g' (k : ℤ) := hcopgk.of_isCoprime_of_dvd_left hg'g
  have hg'D : g' ∣ D := (dvd_pow_self g' (by norm_num)).trans hdvdD
  have h2k : g' ∣ 2 * (k : ℤ) ^ 2 := by
    have : 2 * (k : ℤ) ^ 2 = D + ((m : ℤ) - k) * g := by rw [hDdef, hg]; ring
    rw [this]
    exact dvd_add hg'D (dvd_mul_of_dvd_right hg'g _)
  have hg'2 : g' ∣ 2 := (hcopg'k.pow_right (n := 2)).dvd_of_dvd_mul_right h2k
  have hg'pos : 0 < g' := by
    rcases lt_trichotomy g' 0 with h | h | h
    · exfalso; nlinarith
    · exfalso; rw [h] at hgeq; omega
    · exact h
  have hg'le : g' ≤ 2 := Int.le_of_dvd (by norm_num) hg'2
  have hg'cases : g' = 1 ∨ g' = 2 := by omega
  rcases hg'cases with h1 | h2
  · -- g' = 1
    rw [h1] at hgeq heq'
    have hgM : g ∣ M := ⟨M', by rw [hMeq, hgeq]; ring⟩
    refine ⟨by push_cast; exact hgM, M', ?_, fun hsq => ?_⟩
    · rw [hD]; linarith [heq']
    · have hNn : N = M'.natAbs ^ 2 * (3 * k ^ 2 - m ^ 2) := by
        have : (N : ℤ) = M' ^ 2 * D := by linarith [heq']
        have h3 : ((N : ℕ) : ℤ) = ((M'.natAbs ^ 2 * (3 * k ^ 2 - m ^ 2) : ℕ) : ℤ) := by
          push_cast [Int.natCast_natAbs, sq_abs]
          rw [this, hDdef]
          have hh : m ^ 2 ≤ 3 * k ^ 2 := by nlinarith
          push_cast [Nat.cast_sub hh]; ring
        exact_mod_cast h3
      have hdv : M'.natAbs * M'.natAbs ∣ N := ⟨3 * k ^ 2 - m ^ 2, by rw [hNn]; ring⟩
      exact Nat.isUnit_iff.mp (hsq _ hdv)
  · -- g' = 2 impossible
    exfalso
    subst h2
    have hpar : (m + k) % 2 = 0 := by omega
    have hmodd : m % 2 = 1 := by
      by_contra hc
      have h2m : 2 ∣ m := by omega
      have h2k' : 2 ∣ k := by omega
      have := Nat.dvd_gcd h2m h2k'
      rw [hcop.gcd_eq_one] at this
      omega
    have hkodd : k % 2 = 1 := by omega
    obtain ⟨a, ha⟩ : ∃ a : ℕ, m = 2 * a + 1 := ⟨m / 2, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b : ℕ, k = 2 * b + 1 := ⟨k / 2, by omega⟩
    obtain ⟨s, hs⟩ : ∃ s : ℤ, D = 4 * s + 2 :=
      ⟨3 * (b : ℤ) ^ 2 + 3 * b - (a : ℤ) ^ 2 - a, by rw [hDdef, ha, hb]; push_cast; ring⟩
    obtain ⟨t, ht⟩ := hdvdD
    omega

/-- witness for `thm19_arith`: `(m,k) = (1,2)`, `M = 3`, `N = 11 = 3 k^2 - m^2` (the printed remark), `j = 1`. -/
theorem thm19_wit : ((1 + 2 : ℕ) : ℤ) ∣ (3 : ℤ) ∧ ∃ j : ℤ, ((11 : ℕ) : ℤ) = j ^ 2 * ((3 * 2 ^ 2 - 1 ^ 2 : ℕ) : ℤ) ∧
      (Squarefree 11 → j.natAbs = 1) :=
  thm19_arith 11 1 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ## I-L12.9 -/

theorem l12_9_arith (a b c N X Y : ℕ) (hb : 0 < b) (hc : 0 < c) (hN : 0 < N)
    (hrel : c ^ 2 = a ^ 2 + b ^ 2 + a * b) (hg : Nat.gcd (Nat.gcd a b) c = 1)
    (harea : X ^ 2 * (2 * b + a) = N * b * c ^ 2) (hXY : X * Y = N * b * c) :
    (2 * b + a) ∣ N ∧ ∃ q m : ℕ, N = (2 * b + a) * q ∧ q * b = m ^ 2 ∧ X = m * c ∧ Y = m * (2 * b + a) := by
  obtain ⟨hcb, hcc, -⟩ := Erdos634.Draft.BeesonIsoArith.l12_7 a b c hrel hg
  have hXpos : 0 < X := by
    rcases Nat.eq_zero_or_pos X with h | h
    · subst h; simp at harea; omega
    · exact h
  -- X (2b+a) = Y c
  have hY : X * (2 * b + a) = Y * c := by
    have h1 : X * (X * (2 * b + a)) = X * (Y * c) := by
      calc X * (X * (2 * b + a)) = X ^ 2 * (2 * b + a) := by ring
        _ = N * b * c ^ 2 := harea
        _ = (X * Y) * c := by rw [hXY]; ring
        _ = X * (Y * c) := by ring
    exact Nat.eq_of_mul_eq_mul_left hXpos h1
  have hdvd : (2 * b + a) ∣ N * (b * c ^ 2) := ⟨X ^ 2, by rw [← mul_assoc, ← harea]; ring⟩
  have hcop : Nat.Coprime (2 * b + a) (b * c ^ 2) := Nat.Coprime.mul_right hcb (Nat.Coprime.pow_right 2 hcc)
  obtain ⟨q, hq⟩ : (2 * b + a) ∣ N := hcop.dvd_of_dvd_mul_right hdvd
  have hcsq : c ^ 2 ∣ X ^ 2 := by
    refine ⟨q * b, ?_⟩
    have hpos : 0 < 2 * b + a := by omega
    apply Nat.eq_of_mul_eq_mul_left hpos
    calc (2 * b + a) * X ^ 2 = X ^ 2 * (2 * b + a) := by ring
      _ = N * b * c ^ 2 := harea
      _ = (2 * b + a) * (c ^ 2 * (q * b)) := by rw [hq]; ring
  obtain ⟨m, hm⟩ : c ∣ X := (Nat.pow_dvd_pow_iff (by norm_num)).mp hcsq
  have hXm : X = m * c := by rw [hm]; ring
  have hpos : 0 < 2 * b + a := by omega
  have hqb : q * b = m ^ 2 := by
    have h1 : (2 * b + a) * (c ^ 2 * m ^ 2) = (2 * b + a) * (c ^ 2 * (q * b)) := by
      calc (2 * b + a) * (c ^ 2 * m ^ 2) = X ^ 2 * (2 * b + a) := by rw [hXm]; ring
        _ = N * b * c ^ 2 := harea
        _ = (2 * b + a) * (c ^ 2 * (q * b)) := by rw [hq]; ring
    have h2 := Nat.eq_of_mul_eq_mul_left hpos h1
    exact (Nat.eq_of_mul_eq_mul_left (by positivity) h2).symm
  refine ⟨⟨q, hq⟩, q, m, hq, hqb, hXm, ?_⟩
  have h3 : (m * (2 * b + a)) * c = Y * c := by rw [← hY, hXm]; ring
  exact (Nat.eq_of_mul_eq_mul_right hc h3).symm

/-- real-to-integer bridge: `l12_8` (the area equations of Lemma 12.8) feed `l12_9_arith` when the sides `X, Y` of ABC are
integers (sums of tile edges).  Hypotheses are exactly those of `BeesonRow4B.l12_8`. -/
theorem l12_9_geo (a b c N X Y : ℕ) (α : ℝ) (hb : 0 < b) (hc : 0 < c) (hN : 0 < N)
    (hrel : c ^ 2 = a ^ 2 + b ^ 2 + a * b) (hg : Nat.gcd (Nat.gcd a b) c = 1)
    (hlaw : (a : ℝ) ^ 2 = (b : ℝ) ^ 2 + (c : ℝ) ^ 2 - 2 * b * c * Real.cos α)
    (harea : (X : ℝ) ^ 2 * Real.sin (2 * α) = N * b * c * Real.sin α) (hs : Real.sin α ≠ 0)
    (hbase : (X : ℝ) * Y * Real.sin α = N * b * c * Real.sin α) :
    (2 * b + a) ∣ N ∧ ∃ q m : ℕ, N = (2 * b + a) * q ∧ q * b = m ^ 2 ∧ X = m * c ∧ Y = m * (2 * b + a) := by
  have hrelR : (c : ℝ) ^ 2 = (a : ℝ) ^ 2 + (b : ℝ) ^ 2 + a * b := by exact_mod_cast hrel
  obtain ⟨-, h1, h2⟩ := Erdos634.Draft.BeesonRow4B.l12_8 (a : ℝ) b c X Y N α (by exact_mod_cast hb)
    (by exact_mod_cast hc) hrelR hlaw harea hs hbase
  exact l12_9_arith a b c N X Y hb hc hN hrel hg (by exact_mod_cast h1) (by exact_mod_cast h2)

/-- witness for `l12_9_arith`: Beeson's example `(a,b,c) = (143,25,157)`, `N = 2b+a = 193`, `m = 5`, `X = 785`, `Y = 965`. -/
theorem l12_9_wit : (2 * 25 + 143) ∣ 193 ∧ ∃ q m : ℕ, 193 = (2 * 25 + 143) * q ∧ q * 25 = m ^ 2 ∧ 785 = m * 157 ∧
    965 = m * (2 * 25 + 143) :=
  l12_9_arith 143 25 157 193 785 965 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end Erdos634.Draft.BeesonMap19c

#print axioms Erdos634.Draft.BeesonMap19c.cor8_arith
#print axioms Erdos634.Draft.BeesonMap19c.phi_parallelogram
#print axioms Erdos634.Draft.BeesonMap19c.phi_kite
#print axioms Erdos634.Draft.BeesonMap19c.phi_wit
#print axioms Erdos634.Draft.BeesonMap19c.cor2_wit
#print axioms Erdos634.Draft.BeesonMap19c.thm19_arith
#print axioms Erdos634.Draft.BeesonMap19c.thm19_wit
#print axioms Erdos634.Draft.BeesonMap19c.l12_9_arith
#print axioms Erdos634.Draft.BeesonMap19c.l12_9_geo
#print axioms Erdos634.Draft.BeesonMap19c.l12_9_wit
