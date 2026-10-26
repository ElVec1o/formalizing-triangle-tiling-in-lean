import Mathlib
import Erdos634.Draft.B633EE

/-!
# B633EF: E19 (Prop 19 of Beeson-Laczkovich-Zhang) by descent on `E_{-1,1} : y^2 = x^3 - x^2 + x` with Euler's substitution (partner `E_{2,-3}`)

NOTE, UNAUDITED.  Credit: Beeson-Laczkovich-Zhang (Prop 19), work item `E19_22_PROOFS_2026-10-26` (PROOFS.md CT19, section 6), Euler (the map `(u, v, w) -> (w - uv, u^2 - v^2, (u^2 + v^2)(w - uv))`), Fermat, Mordell.
-/

namespace Erdos634.Draft.B633EF
open Erdos634.Draft.B633EA Erdos634.Draft.B633EB Erdos634.Draft.B633EC

/-- **Euler's map** on `N^2 = xi^4 - xi^2 + 1` and the class identity. -/
theorem euler19 (ξ N : ℚ) (hξ : ξ ^ 2 ≠ 1) (hξ1 : ξ + 1 ≠ 0) (hN : N ^ 2 = ξ ^ 4 - ξ ^ 2 + 1) :
    ((N - ξ) / (ξ ^ 2 - 1) ≠ 0 ∧
      ((ξ ^ 2 + 1) * (N - ξ) / (ξ ^ 2 - 1) ^ 2) ^ 2 = ((N - ξ) / (ξ ^ 2 - 1)) ^ 4 - ((N - ξ) / (ξ ^ 2 - 1)) ^ 2 + 1) ∧
    3 * (-1 + 2 * ξ ^ 2 + 2 * N) * (-1 + 2 * ((N - ξ) / (ξ ^ 2 - 1)) ^ 2 + 2 * ((ξ ^ 2 + 1) * (N - ξ) / (ξ ^ 2 - 1) ^ 2)) =
      (3 * (ξ ^ 2 + N) / (ξ + 1)) ^ 2 := by
  have hd : ξ ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hξ
  have hrel : N ^ 2 - (ξ ^ 4 - ξ ^ 2 + 1) = 0 := by linarith
  have hm : ξ - 1 ≠ 0 := by
    intro h
    apply hξ
    have h1 : ξ = 1 := by linarith
    rw [h1]; norm_num
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · apply div_ne_zero _ hd
    intro h
    have : N = ξ := by linarith
    apply hξ
    rw [this] at hN
    have : (ξ ^ 2 - 1) ^ 2 = 0 := by nlinarith
    have := pow_eq_zero_iff (by norm_num) |>.mp this
    linarith
  · have key : ((ξ ^ 2 + 1) * (N - ξ) / (ξ ^ 2 - 1) ^ 2) ^ 2 - (((N - ξ) / (ξ ^ 2 - 1)) ^ 4 - ((N - ξ) / (ξ ^ 2 - 1)) ^ 2 + 1) =
        ((-N ^ 2 + 4 * N * ξ + ξ ^ 4 - 5 * ξ ^ 2 + 1) / ((ξ - 1) ^ 4 * (ξ + 1) ^ 4)) * (N ^ 2 - (ξ ^ 4 - ξ ^ 2 + 1)) := by
      field_simp
      ring
    rw [hrel, mul_zero] at key
    linarith
  · have key : 3 * (-1 + 2 * ξ ^ 2 + 2 * N) * (-1 + 2 * ((N - ξ) / (ξ ^ 2 - 1)) ^ 2 + 2 * ((ξ ^ 2 + 1) * (N - ξ) / (ξ ^ 2 - 1) ^ 2)) -
        (3 * (ξ ^ 2 + N) / (ξ + 1)) ^ 2 =
        ((3 * (ξ + 1) ^ 2 * (4 * N + 5 * ξ ^ 2 - 2 * ξ - 1)) / ((ξ - 1) ^ 2 * (ξ + 1) ^ 4)) * (N ^ 2 - (ξ ^ 4 - ξ ^ 2 + 1)) := by
      field_simp
      ring
    rw [hrel, mul_zero] at key
    linarith

theorem class19 (x y : ℚ) (h : OnC (-1) 1 x y) (hx : x ≠ 0) :
    ∃ (M e : ℕ) (w : ℤ), 0 < M ∧ 0 < e ∧ Nat.Coprime M e ∧ x = ((M : ℚ) / e) ^ 2 ∧
      (y = (M : ℚ) * w / e ^ 3 ∨ y = -((M : ℚ) * w / e ^ 3)) ∧ 0 ≤ w ∧
      w ^ 2 = (M : ℤ) ^ 4 - (M : ℤ) ^ 2 * (e : ℤ) ^ 2 + (e : ℤ) ^ 4 ∧ Hh x = max (M ^ 2) (e ^ 2) := by
  obtain ⟨m, k, e, he, hcop, hxe, hye, hk⟩ := lowest_terms (-1) 1 x y hx h
  have hcopZ : IsCoprime m (e : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using hcop)
  have hm : m ≠ 0 := by intro h0; apply hx; rw [hxe, h0]; simp
  obtain ⟨d, M0, N, b1, hsq, hmd, hM0, hb, hcd, hN⟩ := class_decomp (-1) 1 m e k (by norm_num) hcopZ hm hk
  have hd : d = 1 ∨ d = -1 := by
    have h1 : d.natAbs * b1.natAbs = 1 := by
      have := congrArg Int.natAbs hb
      rw [Int.natAbs_mul] at this
      simpa using this.symm
    have : d.natAbs = 1 := Nat.eq_one_of_mul_eq_one_right h1
    omega
  have hM04 : 0 < M0 ^ 4 := by positivity
  have hX1 : 0 ≤ M0 ^ 2 * (e : ℤ) ^ 2 := by positivity
  have hX2 : 0 ≤ (e : ℤ) ^ 4 := by positivity
  rcases hd with rfl | rfl
  · have hb1 : b1 = 1 := by linarith
    subst hb1
    set M : ℕ := M0.natAbs with hMdef
    have hMpos : 0 < M := Int.natAbs_pos.mpr hM0
    have hMsq : (M : ℤ) ^ 2 = M0 ^ 2 := by rw [hMdef]; push_cast; exact sq_abs M0
    refine ⟨M, e, (N.natAbs : ℤ), hMpos, he, ?_, ?_, ?_, by positivity, ?_, ?_⟩
    · have : Nat.Coprime (M ^ 2) e := by
        have h2 : m.natAbs = M ^ 2 := by
          rw [hmd, one_mul, Int.natAbs_pow]
        rwa [h2] at hcop
      exact (Nat.coprime_pow_left_iff (by norm_num) _ _).mp this
    · rw [hxe, hmd]
      have : ((M0 : ℚ)) ^ 2 = (M : ℚ) ^ 2 := by exact_mod_cast hMsq.symm
      push_cast; rw [one_mul, this]; ring
    · have hk2 : k ^ 2 = ((M : ℤ) * (N.natAbs : ℤ)) ^ 2 := by
        have e2 : k ^ 2 = M0 ^ 2 * N ^ 2 := by
          rw [hmd] at hk
          linear_combination hk - M0 ^ 2 * hN
        rw [e2, mul_pow, hMsq]
        have h4 : ((N.natAbs : ℤ)) ^ 2 = N ^ 2 := by simp [sq_abs]
        rw [h4]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hk2 with h3 | h3
      · left; rw [hye, h3]; push_cast; ring
      · right; rw [hye, h3]; push_cast; ring
    · have := hN
      simp only [one_mul] at this
      have h4 : ((N.natAbs : ℤ)) ^ 2 = N ^ 2 := by rw [Int.natCast_natAbs, sq_abs]
      rw [h4, this]
      have h5 : (M : ℤ) ^ 4 = M0 ^ 4 := by rw [show (M : ℤ) ^ 4 = ((M : ℤ) ^ 2) ^ 2 by ring, hMsq]; ring
      rw [h5, hMsq]; ring
    · have := Hh_pt m e he hcop
      rw [← hxe] at this
      rw [this]
      have h2 : m.natAbs = M ^ 2 := by
        rw [hmd, one_mul, Int.natAbs_pow]
      rw [h2]
  · exfalso
    have hb1 : b1 = -1 := by linarith
    subst hb1
    nlinarith [sq_nonneg N]

theorem class19' (x y : ℚ) (h : OnC 2 (-3) x y) (hx : x ≠ 0) :
    ∃ ζ : ℚ, ζ ≠ 0 ∧ (x = ζ ^ 2 ∨ x = -ζ ^ 2 ∨ x = 3 * ζ ^ 2 ∨ x = -3 * ζ ^ 2) := by
  obtain ⟨m, k, e, he, hcop, hxe, hye, hk⟩ := lowest_terms 2 (-3) x y hx h
  have hcopZ : IsCoprime m (e : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using hcop)
  have hm : m ≠ 0 := by intro h0; apply hx; rw [hxe, h0]; simp
  have heq : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
  obtain ⟨d, M, N, b1, hsq, hmd, hM, hb, hcd, hN⟩ := class_decomp 2 (-3) m e k (by norm_num) hcopZ hm hk
  have hMq : (M : ℚ) ≠ 0 := by exact_mod_cast hM
  have hxd : x = (d : ℚ) * ((M : ℚ) / e) ^ 2 := by rw [hxe, hmd]; push_cast; field_simp
  refine ⟨(M : ℚ) / e, div_ne_zero hMq heq, ?_⟩
  rcases d_cases3 d b1 hb with rfl | rfl | rfl | rfl
  · left; rw [hxd]; push_cast; ring
  · right; left; rw [hxd]; push_cast; ring
  · right; right; left; rw [hxd]; push_cast; ring
  · right; right; right; rw [hxd]; push_cast; ring

/-- Step on the partner `E_{2,-3}` when the class of `x'` is `1` or `-3` -/
theorem hE19 (x' y' : ℚ) (h : OnC 2 (-3) x' y') (hx : x' ≠ 0) (hc : ∃ ζ : ℚ, ζ ≠ 0 ∧ (x' = ζ ^ 2 ∨ x' = -3 * ζ ^ 2)) :
    ∃ η Y : ℚ, η ≠ 0 ∧ OnC 2 (-3) (η ^ 2) Y ∧ (Y / (2 * η ^ 2)) ^ 2 = (y' / (2 * x')) ^ 2 := by
  obtain ⟨ζ, hζ, hcase⟩ := hc
  rcases hcase with h1 | h1
  · exact ⟨ζ, y', hζ, by rw [← h1]; exact h, by rw [← h1]⟩
  · have hP := trans_zero 2 (-3) x' y' hx h
    have hη2 : (1 / ζ) ^ 2 = -3 / x' := by rw [h1]; field_simp
    refine ⟨1 / ζ, -(-3 : ℤ) * y' / x' ^ 2, one_div_ne_zero hζ, ?_, ?_⟩
    · rw [hη2]; push_cast at hP ⊢; exact hP
    · rw [hη2]; push_cast; rw [h1]; field_simp

theorem hh_xi2 (M e : ℕ) (w : ℤ) (hM : 0 < M) (he : 0 < e) (hw0 : 0 ≤ w)
    (hw2 : w ^ 2 = (M : ℤ) ^ 4 - (M : ℤ) ^ 2 * (e : ℤ) ^ 2 + (e : ℤ) ^ 4)
    (hne : (M : ℤ) ^ 2 - (e : ℤ) ^ 2 ≠ 0) :
    Hh ((((w - (M : ℤ) * e : ℤ) : ℚ) / (((M : ℤ) ^ 2 - (e : ℤ) ^ 2 : ℤ) : ℚ)) ^ 2) ≤ (max (M ^ 2) (e ^ 2)) ^ 2 := by
  set p : ℤ := w - (M : ℤ) * e with hp
  set q : ℤ := (M : ℤ) ^ 2 - (e : ℤ) ^ 2 with hq
  have hsq : (((p : ℤ) : ℚ) / ((q : ℤ) : ℚ)) ^ 2 = (((p ^ 2 : ℤ)) : ℚ) / (((q ^ 2 : ℤ)) : ℚ) := by
    push_cast; rw [div_pow]
  rw [hsq]
  refine (Hh_div_le (p ^ 2) (q ^ 2) (pow_ne_zero 2 hne)).trans ?_
  set T : ℕ := max (M ^ 2) (e ^ 2) with hT
  have hTz : (T : ℤ) = max ((M : ℤ) ^ 2) ((e : ℤ) ^ 2) := by rw [hT, Nat.cast_max]; push_cast; rfl
  have hMT : (M : ℤ) ^ 2 ≤ T := by rw [hTz]; exact le_max_left _ _
  have heT : (e : ℤ) ^ 2 ≤ T := by rw [hTz]; exact le_max_right _ _
  have hM2 : 0 ≤ (M : ℤ) ^ 2 := by positivity
  have he2 : 0 ≤ (e : ℤ) ^ 2 := by positivity
  have hT0 : (0 : ℤ) ≤ T := by linarith
  have hwT : w ≤ T := by
    by_contra hh; push Not at hh
    nlinarith [mul_nonneg hM2 he2]
  have hMe0 : 0 ≤ (M : ℤ) * e := by positivity
  have hMeT : (M : ℤ) * e ≤ T := by
    by_contra hh; push Not at hh
    nlinarith [mul_nonneg hM2 he2]
  have hpT : p.natAbs ≤ T := by
    generalize (M : ℤ) * e = A at *
    omega
  have hqT : q.natAbs ≤ T := by omega
  have h1 : (p ^ 2).natAbs ≤ T ^ 2 := by rw [Int.natAbs_pow]; exact Nat.pow_le_pow_left hpT 2
  have h2 : (q ^ 2).natAbs ≤ T ^ 2 := by rw [Int.natAbs_pow]; exact Nat.pow_le_pow_left hqT 2
  exact max_le h1 h2

theorem census19_table : ∀ e ∈ Finset.Icc (1 : ℕ) 6, ∀ m ∈ Finset.Icc (-39 : ℤ) 39, m ≠ 0 → Nat.Coprime m.natAbs e →
    Int.sqrt (m * (m ^ 2 + (-1) * m * (e : ℤ) ^ 2 + 1 * (e : ℤ) ^ 4)) * Int.sqrt (m * (m ^ 2 + (-1) * m * (e : ℤ) ^ 2 + 1 * (e : ℤ) ^ 4)) =
      m * (m ^ 2 + (-1) * m * (e : ℤ) ^ 2 + 1 * (e : ℤ) ^ 4) → e = 1 ∧ m = 1 := by
  decide +kernel

theorem census19 (x y : ℚ) (h : OnC (-1) 1 x y) (hx : x ≠ 0) (hH : Hh x ≤ 39) : x = 1 := by
  obtain ⟨m, k, e, he, hcop, hxe, hye, hk⟩ := lowest_terms (-1) 1 x y hx h
  have hm : m ≠ 0 := by intro h0; apply hx; rw [hxe, h0]; simp
  have hHx : Hh x = max m.natAbs (e ^ 2) := by rw [hxe]; exact Hh_pt m e he hcop
  rw [hHx] at hH
  have h1 : m.natAbs ≤ 39 := le_trans (le_max_left _ _) hH
  have h2 : e ^ 2 ≤ 39 := le_trans (le_max_right _ _) hH
  have he6 : e ≤ 6 := by nlinarith
  have hsq : Int.sqrt (m * (m ^ 2 + (-1) * m * (e : ℤ) ^ 2 + 1 * (e : ℤ) ^ 4)) *
      Int.sqrt (m * (m ^ 2 + (-1) * m * (e : ℤ) ^ 2 + 1 * (e : ℤ) ^ 4)) =
      m * (m ^ 2 + (-1) * m * (e : ℤ) ^ 2 + 1 * (e : ℤ) ^ 4) := by
    rw [← hk, show k ^ 2 = k * k by ring, Int.sqrt_eq]
    have := Int.natAbs_mul_self' k
    exact_mod_cast this
  obtain ⟨he1, hm1⟩ := census19_table e (Finset.mem_Icc.mpr ⟨he, he6⟩) m (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hm hcop hsq
  subst he1; subst hm1
  rw [hxe]; norm_num

theorem root19 (x : ℚ) (h : OnC (-1) 1 x 0) (hx : x ≠ 0) : x = 1 := by
  exfalso
  unfold OnC at h
  push_cast at h
  have : x * (x ^ 2 - x + 1) = 0 := by linarith
  rcases mul_eq_zero.mp this with h0 | h0
  · exact hx h0
  · nlinarith [sq_nonneg (2 * x - 1)]

theorem hF19 : ∀ (m k : ℤ) (e : ℕ), 0 < e → Nat.Coprime m.natAbs e → m ≠ 0 → k ≠ 0 →
    k ^ 2 = m * (m ^ 2 + (-1) * m * (e : ℤ) ^ 2 + 1 * (e : ℤ) ^ 4) →
    3 * (max m.natAbs (e ^ 2)) ^ 4 ≤ 32 * max ((m ^ 2 - 1 * (e : ℤ) ^ 4).natAbs ^ 2) ((2 * (e : ℤ) * k).natAbs ^ 2) := by
  intro m k e he hcop hm hk0 hk
  set E : ℤ := (e : ℤ) ^ 2 with hE
  have hE0 : 0 < E := by positivity
  have hmpos : 0 < m := by
    by_contra hneg
    push Not at hneg
    have hm' : m < 0 := lt_of_le_of_ne hneg hm
    have h1 : 0 < k ^ 2 := by positivity
    have h2 : k ^ 2 = m * (m ^ 2 - m * E + E ^ 2) := by rw [hk, hE]; ring
    nlinarith [sq_nonneg (m - E), sq_nonneg E, sq_nonneg m]
  have hTz : (((max m.natAbs (e ^ 2) : ℕ)) : ℤ) = max m E := by
    rw [Nat.cast_max, hE]; push_cast
    rw [abs_of_pos hmpos]
  have hk2 : k ^ 2 = m * (m ^ 2 - m * E + E ^ 2) := by rw [hk, hE]; ring
  have hkpos : 0 < k ^ 2 := by positivity
  -- three cases
  have key : 3 * (max m E) ^ 4 ≤ 32 * max ((m ^ 2 - E ^ 2) ^ 2) (4 * E * k ^ 2) := by
    rcases le_or_gt (2 * E) m with hA | hA
    · have hmax : max m E = m := max_eq_left (by linarith)
      rw [hmax]
      have hn : 3 * m ^ 2 ≤ 4 * (m ^ 2 - E ^ 2) := by nlinarith
      have hn2 : 9 * m ^ 4 ≤ 16 * (m ^ 2 - E ^ 2) ^ 2 := by nlinarith [sq_nonneg m]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
      nlinarith [sq_nonneg (m ^ 2)]
    · rcases le_or_gt (2 * m) E with hB | hB
      · have hmax : max m E = E := max_eq_right (by linarith)
        rw [hmax]
        have hn : 3 * E ^ 2 ≤ 4 * (E ^ 2 - m ^ 2) := by nlinarith
        have hn2 : 9 * E ^ 4 ≤ 16 * (m ^ 2 - E ^ 2) ^ 2 := by nlinarith [sq_nonneg E]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
        nlinarith [sq_nonneg (E ^ 2)]
      · have hmax : max m E ≤ 2 * E := max_le (by linarith) (by linarith)
        have h4 : (max m E) ^ 4 ≤ (2 * E) ^ 4 := pow_le_pow_left₀ (le_trans hE0.le (le_max_right _ _)) hmax 4
        have hq : 3 * E ^ 2 ≤ 4 * (m ^ 2 - m * E + E ^ 2) := by nlinarith [sq_nonneg (2 * m - E)]
        have hk3 : 3 * E ^ 3 < 8 * k ^ 2 := by
          rw [hk2]
          nlinarith [mul_pos hE0 hE0, sq_nonneg (2 * m - E), mul_pos (by linarith : 0 < 2 * m - E) hE0]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
        nlinarith [pow_pos hE0 4]
  have hnz : (((m ^ 2 - 1 * (e : ℤ) ^ 4).natAbs ^ 2 : ℕ) : ℤ) = (m ^ 2 - E ^ 2) ^ 2 := by
    push_cast; rw [sq_abs, hE]; ring
  have hfz : ((((2 * (e : ℤ) * k).natAbs ^ 2 : ℕ)) : ℤ) = 4 * E * k ^ 2 := by
    push_cast; rw [sq_abs, hE]; ring
  have hfinal : 3 * (max m.natAbs (e ^ 2)) ^ 4 ≤ 32 * max ((m ^ 2 - 1 * (e : ℤ) ^ 4).natAbs ^ 2) ((2 * (e : ℤ) * k).natAbs ^ 2) := by
    have h := key
    rw [← hTz, ← hnz, ← hfz] at h
    exact_mod_cast h
  exact hfinal

theorem step19 (x y : ℚ) (h : OnC (-1) 1 x y) (hx : x ≠ 0) (hy : y ≠ 0) (hx1 : x ≠ 1) (hB : 39 < Hh x) :
    ∃ xQ yQ : ℚ, OnC (-1) 1 xQ yQ ∧ xQ ≠ 0 ∧ yQ ≠ 0 ∧ xQ ≠ 1 ∧ Hh xQ < Hh x := by
  obtain ⟨M, e, w, hMp, hep, hcop, hxe, hyy, hw0, hw2, hHx⟩ := class19 x y h hx
  have hMq : (M : ℚ) ≠ 0 := by exact_mod_cast hMp.ne'
  have heq : (e : ℚ) ≠ 0 := by exact_mod_cast hep.ne'
  set ξ : ℚ := (M : ℚ) / e with hξdef
  have hξpos : 0 < ξ := by positivity
  have hξne : ξ ≠ 0 := hξpos.ne'
  set y1 : ℚ := (M : ℚ) * w / (e : ℚ) ^ 3 with hy1
  have hP1 : OnC (-1) 1 (ξ ^ 2) y1 := by
    have hy2 : y ^ 2 = y1 ^ 2 := by rcases hyy with h1 | h1 <;> rw [h1] <;> ring
    unfold OnC at h ⊢
    rw [← hxe]
    linarith
  set N0 : ℚ := (w : ℚ) / (e : ℚ) ^ 2 with hN0
  have hw2q : (w : ℚ) ^ 2 = (M : ℚ) ^ 4 - (M : ℚ) ^ 2 * (e : ℚ) ^ 2 + (e : ℚ) ^ 4 := by exact_mod_cast hw2
  have hN0rel : N0 ^ 2 = ξ ^ 4 - ξ ^ 2 + 1 := by
    rw [hN0, hξdef]; field_simp; linarith
  have hy1N : y1 / ξ = N0 := by rw [hy1, hN0, hξdef]; field_simp
  have hξ2 : ξ ^ 2 ≠ 1 := by rw [← hxe]; exact hx1
  have hξ1 : ξ + 1 ≠ 0 := by positivity
  obtain ⟨⟨hξ2ne, hN2⟩, hcls⟩ := euler19 ξ N0 hξ2 hξ1 hN0rel
  set ξ2 : ℚ := (N0 - ξ) / (ξ ^ 2 - 1) with hξ2def
  set N2 : ℚ := (ξ ^ 2 + 1) * (N0 - ξ) / (ξ ^ 2 - 1) ^ 2 with hN2def
  have hP1s : OnC (-1) 1 (ξ2 ^ 2) (ξ2 * N2) := by
    unfold OnC; push_cast
    have : (ξ2 * N2) ^ 2 = ξ2 ^ 2 * N2 ^ 2 := by ring
    rw [this, hN2]; ring
  -- the preimages
  obtain ⟨hPp, hprodP⟩ := phih_pre (-1) 1 y1 ξ hξne hP1
  obtain ⟨hPs, hprodS⟩ := phih_pre (-1) 1 (ξ2 * N2) ξ2 hξ2ne hP1s
  have e1 : (-2 * (-1) : ℤ) = 2 := by norm_num
  have e2 : ((-1) ^ 2 - 4 * 1 : ℤ) = -3 := by norm_num
  set x'P : ℚ := ((-1 : ℤ) : ℚ) + 2 * ξ ^ 2 + 2 * y1 / ξ with hx'P
  set x'S : ℚ := ((-1 : ℤ) : ℚ) + 2 * ξ2 ^ 2 + 2 * (ξ2 * N2) / ξ2 with hx'S
  have hx'Pv : x'P = -1 + 2 * ξ ^ 2 + 2 * N0 := by
    rw [hx'P, mul_div_assoc, hy1N]; push_cast; ring
  have hx'Sv : x'S = -1 + 2 * ξ2 ^ 2 + 2 * N2 := by
    rw [hx'S]; push_cast; field_simp
  have hx'Pne : x'P ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hprodP; norm_num at hprodP
  have hx'Sne : x'S ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hprodS; norm_num at hprodS
  have hclsq : 3 * x'P * x'S = (3 * (ξ ^ 2 + N0) / (ξ + 1)) ^ 2 := by
    rw [hx'Pv, hx'Sv]; exact hcls
  -- class of x'P
  have hPp' : OnC 2 (-3) x'P (-2 * ξ * x'P) := by
    have := hPp; rw [e1, e2] at this; exact this
  obtain ⟨ζ, hζ, hclass⟩ := class19' x'P _ hPp' hx'Pne
  -- choose the point P_* and a point Q
  have hE' : ∀ x' y' : ℚ, OnC (-2 * (-1)) ((-1) ^ 2 - 4 * 1) x' y' → x' ≠ 0 →
      (∃ ζ : ℚ, ζ ≠ 0 ∧ (x' = ζ ^ 2 ∨ x' = -3 * ζ ^ 2)) →
      ∃ η Y : ℚ, η ≠ 0 ∧ OnC (-2 * (-1)) ((-1) ^ 2 - 4 * 1) (η ^ 2) Y ∧ (Y / (2 * η ^ 2)) ^ 2 = (y' / (2 * x')) ^ 2 := by
    intro x' y' h' hne hc
    rw [e1, e2] at h' ⊢
    exact hE19 x' y' h' hne hc
  have hb' : (((-1 : ℤ)) : ℚ) ^ 2 - 4 * ((1 : ℤ) : ℚ) ≠ 0 := by norm_num
  have hzP : ∀ hc : (∃ ζ : ℚ, ζ ≠ 0 ∧ (x'P = ζ ^ 2 ∨ x'P = -3 * ζ ^ 2)),
      ∃ (xQ yQ z : ℚ), OnC (-1) 1 xQ yQ ∧ xQ ≠ 0 ∧ yQ ≠ 0 ∧ z ≠ 0 ∧ z ^ 2 = ((xQ ^ 2 - (1 : ℤ)) / (2 * yQ)) ^ 2 ∧
        Hh (z ^ 2) ≤ Hh x ^ 2 := by
    intro hc
    obtain ⟨xQ, yQ, hQ, hxQ, hyQ, hd⟩ := step_generic_P (-1) 1 (by norm_num) hb' y1 ξ hξne hP1
      (fun x' => ∃ ζ : ℚ, ζ ≠ 0 ∧ (x' = ζ ^ 2 ∨ x' = -3 * ζ ^ 2)) hc hE'
    refine ⟨xQ, yQ, ξ, hQ, hxQ, hyQ, hξne, hd, ?_⟩
    rw [← hxe]
    exact Nat.le_self_pow (by norm_num) _
  have hzS : ∀ hc : (∃ ζ : ℚ, ζ ≠ 0 ∧ (x'S = ζ ^ 2 ∨ x'S = -3 * ζ ^ 2)),
      ∃ (xQ yQ z : ℚ), OnC (-1) 1 xQ yQ ∧ xQ ≠ 0 ∧ yQ ≠ 0 ∧ z ≠ 0 ∧ z ^ 2 = ((xQ ^ 2 - (1 : ℤ)) / (2 * yQ)) ^ 2 ∧
        Hh (z ^ 2) ≤ Hh x ^ 2 := by
    intro hc
    obtain ⟨xQ, yQ, hQ, hxQ, hyQ, hd⟩ := step_generic_P (-1) 1 (by norm_num) hb' (ξ2 * N2) ξ2 hξ2ne hP1s
      (fun x' => ∃ ζ : ℚ, ζ ≠ 0 ∧ (x' = ζ ^ 2 ∨ x' = -3 * ζ ^ 2)) hc hE'
    refine ⟨xQ, yQ, ξ2, hQ, hxQ, hyQ, hξ2ne, hd, ?_⟩
    have hne : (M : ℤ) ^ 2 - (e : ℤ) ^ 2 ≠ 0 := by
      intro h0
      apply hξ2
      have : (M : ℚ) ^ 2 = (e : ℚ) ^ 2 := by exact_mod_cast (by linarith : (M : ℤ) ^ 2 = (e : ℤ) ^ 2)
      rw [hξdef]; field_simp; exact this
    have hξ2v : ξ2 = (((w - (M : ℤ) * e : ℤ) : ℚ)) / (((M : ℤ) ^ 2 - (e : ℤ) ^ 2 : ℤ) : ℚ) := by
      have hq : ((M : ℚ) ^ 2 - (e : ℚ) ^ 2) ≠ 0 := by exact_mod_cast hne
      rw [hξ2def, hN0, hξdef]; push_cast
      have hq2 : ((M : ℚ) / e) ^ 2 - 1 ≠ 0 := by
        intro h0; apply hq; field_simp at h0; linarith
      field_simp
    rw [hξ2v, hHx]
    exact hh_xi2 M e w hMp hep hw0 hw2 hne
  have key : ∃ (xQ yQ z : ℚ), OnC (-1) 1 xQ yQ ∧ xQ ≠ 0 ∧ yQ ≠ 0 ∧ z ≠ 0 ∧ z ^ 2 = ((xQ ^ 2 - (1 : ℤ)) / (2 * yQ)) ^ 2 ∧
      Hh (z ^ 2) ≤ Hh x ^ 2 := by
    have hSne : 3 * (ξ ^ 2 + N0) / (ξ + 1) ≠ 0 := by
      intro h0
      rw [h0] at hclsq
      have : 3 * x'P * x'S = 0 := by rw [hclsq]; ring
      rcases mul_eq_zero.mp this with h1 | h1
      · rcases mul_eq_zero.mp h1 with h2 | h2
        · norm_num at h2
        · exact hx'Pne h2
      · exact hx'Sne h1
    rcases hclass with hc | hc | hc | hc
    · exact hzP ⟨ζ, hζ, Or.inl hc⟩
    · -- x'P = -ζ^2 : x'S = -3 (S/(3ζ))^2
      refine hzS ⟨(3 * (ξ ^ 2 + N0) / (ξ + 1)) / (3 * ζ), div_ne_zero hSne (mul_ne_zero (by norm_num) hζ), Or.inr ?_⟩
      rw [hc] at hclsq
      have : x'S = (3 * (ξ ^ 2 + N0) / (ξ + 1)) ^ 2 / (3 * (-ζ ^ 2)) := by
        rw [eq_div_iff (by simpa using hζ)]; linarith
      rw [this]; field_simp
    · -- x'P = 3 ζ^2 : x'S = (S/(3ζ))^2
      refine hzS ⟨(3 * (ξ ^ 2 + N0) / (ξ + 1)) / (3 * ζ), div_ne_zero hSne (mul_ne_zero (by norm_num) hζ), Or.inl ?_⟩
      rw [hc] at hclsq
      have : x'S = (3 * (ξ ^ 2 + N0) / (ξ + 1)) ^ 2 / (3 * (3 * ζ ^ 2)) := by
        rw [eq_div_iff (mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hζ)))]; linarith
      rw [this]; field_simp
    · exact hzP ⟨ζ, hζ, Or.inr hc⟩
  obtain ⟨xQ, yQ, z, hQ, hxQ, hyQ, hz, hd, hzH⟩ := key
  have hsz := size_step (-1) 1 (by norm_num) (by norm_num) 3 32 hF19 xQ yQ (z ^ 2) hQ hxQ hyQ hd
  refine ⟨xQ, yQ, hQ, hxQ, hyQ, ?_, ?_⟩
  · intro h1
    apply hz
    rw [h1] at hd
    have : z ^ 2 = 0 := by rw [hd]; push_cast; ring
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  · by_contra hlt
    push Not at hlt
    have hG : (4 * (1 : ℤ).natAbs * ((1 : ℤ).natAbs * ((-1 : ℤ) ^ 2 - 4 * 1).natAbs)) = 12 := by norm_num
    rw [hG] at hsz
    have hH4 : Hh x ^ 4 ≤ Hh xQ ^ 4 := Nat.pow_le_pow_left hlt 4
    have h3 : 3 * Hh x ^ 4 ≤ 32 * 12 ^ 2 * Hh x ^ 2 := by
      calc 3 * Hh x ^ 4 ≤ 3 * Hh xQ ^ 4 := Nat.mul_le_mul_left 3 hH4
        _ ≤ 32 * 12 ^ 2 * Hh (z ^ 2) := hsz
        _ ≤ 32 * 12 ^ 2 * Hh x ^ 2 := Nat.mul_le_mul_left _ hzH
    have h4 : 40 ^ 2 ≤ Hh x ^ 2 := Nat.pow_le_pow_left hB 2
    have h5 : Hh x ^ 4 = Hh x ^ 2 * Hh x ^ 2 := by ring
    nlinarith [Nat.zero_le (Hh x ^ 2)]

theorem CT19 : ∀ x y : ℚ, OnC (-1) 1 x y → x ≠ 0 → x = 1 := by
  intro x y h hx
  have := descent (-1) 1 {x | x = 1} 39 (fun x y h hx hH => census19 x y h hx hH)
    (fun x h hx => root19 x h hx) (fun x y h hx hy hnot hB => step19 x y h hx hy hnot hB) x y h hx
  exact this

theorem sq_of_scaled (g n : ℤ) (hg : g ≠ 0) (h : IsSquare (g * g * n)) : IsSquare n := by
  obtain ⟨f, hf⟩ := h
  have h1 : g ^ 2 ∣ f ^ 2 := ⟨n, by rw [show f ^ 2 = f * f by ring, ← hf]; ring⟩
  have h2 : g ∣ f := (Int.pow_dvd_pow_iff (by norm_num)).mp h1
  obtain ⟨f1, hf1⟩ := h2
  refine ⟨f1, ?_⟩
  have : g * g * n = g * g * (f1 * f1) := by rw [hf, hf1]; ring
  exact mul_left_cancel₀ (mul_ne_zero hg hg) this

theorem E19_core (X Y : ℤ) (hX : 0 < X) (hY : 0 < Y) (hcop : Int.gcd X Y = 1)
    (h1 : IsSquare (X * (X + Y))) (h2 : IsSquare (X ^ 2 + X * Y + Y ^ 2)) : False := by
  obtain ⟨f1, hf1⟩ := h1
  obtain ⟨c1, hc1⟩ := h2
  have hcop2 : Int.gcd X (X + Y) = 1 := by
    have : Int.gcd X (X + Y) = Int.gcd X Y := by
      rw [Int.gcd_comm X (X + Y), Int.gcd_comm X Y]
      simp [Int.gcd_add_self_left]
    rw [this]; exact hcop
  obtain ⟨u0, hu0⟩ := Int.sq_of_gcd_eq_one hcop2 (c := f1) (by rw [hf1]; ring)
  have hcop3 : Int.gcd (X + Y) X = 1 := by rw [Int.gcd_comm]; exact hcop2
  obtain ⟨v0, hv0⟩ := Int.sq_of_gcd_eq_one hcop3 (c := f1) (by rw [mul_comm, hf1]; ring)
  have hXu : X = u0 ^ 2 := by
    rcases hu0 with h | h
    · exact h
    · nlinarith [sq_nonneg u0]
  have hXv : X + Y = v0 ^ 2 := by
    rcases hv0 with h | h
    · exact h
    · nlinarith [sq_nonneg v0]
  set u : ℤ := (u0.natAbs : ℤ) with hu
  set v : ℤ := (v0.natAbs : ℤ) with hv
  have hu2 : u ^ 2 = u0 ^ 2 := by rw [hu]; simp [sq_abs]
  have hv2 : v ^ 2 = v0 ^ 2 := by rw [hv]; simp [sq_abs]
  have hu0' : 0 < u := by
    have : u0 ≠ 0 := by intro h; rw [h] at hXu; nlinarith
    rw [hu]; exact_mod_cast Int.natAbs_pos.mpr this
  have hv0' : 0 < v := by
    have : v0 ≠ 0 := by intro h; rw [h] at hXv; nlinarith
    rw [hv]; exact_mod_cast Int.natAbs_pos.mpr this
  have hXu' : X = u ^ 2 := by rw [hu2]; exact hXu
  have hYv : Y = v ^ 2 - u ^ 2 := by rw [hu2, hv2]; linarith
  have hc1' : c1 ^ 2 = u ^ 4 - u ^ 2 * v ^ 2 + v ^ 4 := by
    have : c1 ^ 2 = X ^ 2 + X * Y + Y ^ 2 := by rw [sq, ← hc1]
    rw [this, hXu', hYv]; ring
  have huq : (u : ℚ) ≠ 0 := by exact_mod_cast hu0'.ne'
  have hvq : (v : ℚ) ≠ 0 := by exact_mod_cast hv0'.ne'
  have hP : OnC (-1) 1 ((u : ℚ) ^ 2 / (v : ℚ) ^ 2) ((u : ℚ) * c1 / (v : ℚ) ^ 3) := by
    unfold OnC; push_cast
    have hc1q : (c1 : ℚ) ^ 2 = (u : ℚ) ^ 4 - (u : ℚ) ^ 2 * (v : ℚ) ^ 2 + (v : ℚ) ^ 4 := by exact_mod_cast hc1'
    have key : ((u : ℚ) * c1 / (v : ℚ) ^ 3) ^ 2 - (((u : ℚ) ^ 2 / (v : ℚ) ^ 2) ^ 3 + (-1) * ((u : ℚ) ^ 2 / (v : ℚ) ^ 2) ^ 2 +
        1 * ((u : ℚ) ^ 2 / (v : ℚ) ^ 2)) =
        ((u : ℚ) ^ 2 / (v : ℚ) ^ 6) * ((c1 : ℚ) ^ 2 - ((u : ℚ) ^ 4 - (u : ℚ) ^ 2 * (v : ℚ) ^ 2 + (v : ℚ) ^ 4)) := by
      field_simp; ring
    have h0 : (c1 : ℚ) ^ 2 - ((u : ℚ) ^ 4 - (u : ℚ) ^ 2 * (v : ℚ) ^ 2 + (v : ℚ) ^ 4) = 0 := by rw [hc1q]; ring
    rw [h0, mul_zero] at key
    linarith
  have hx1 := CT19 _ _ hP (div_ne_zero (pow_ne_zero 2 huq) (pow_ne_zero 2 hvq))
  have : (u : ℚ) ^ 2 = (v : ℚ) ^ 2 := by
    field_simp at hx1; exact hx1
  have : u ^ 2 = v ^ 2 := by exact_mod_cast this
  nlinarith

/-- **E19** (Prop 19 of Beeson-Laczkovich-Zhang) exactly as in `B633ND.E19`. -/
theorem E19_proved : ∀ a b : ℤ, 0 < a → 0 < b → IsSquare (a ^ 2 + b ^ 2 + a * b) → ¬ IsSquare (a * (a + b)) := by
  intro a b ha hb hc hf
  have hg0 : 0 < Int.gcd a b := Int.gcd_pos_of_ne_zero_left b ha.ne'
  set g : ℤ := (Int.gcd a b : ℤ) with hg
  have hgpos : 0 < g := by rw [hg]; exact_mod_cast hg0
  have hgZ : g ≠ 0 := hgpos.ne'
  have hga : g ∣ a := Int.gcd_dvd_left a b
  have hgb : g ∣ b := Int.gcd_dvd_right a b
  obtain ⟨X, hX⟩ := hga
  obtain ⟨Y, hY⟩ := hgb
  have hXp : 0 < X := by
    by_contra h0; push Not at h0; nlinarith
  have hYp : 0 < Y := by
    by_contra h0; push Not at h0; nlinarith
  have hcop : Int.gcd X Y = 1 := by
    have h := Int.gcd_div_gcd_div_gcd (i := a) (j := b) hg0
    have e1 : a / g = X := by
      have : a / g = g * X / g := by rw [← hX]
      rw [this]; exact Int.mul_ediv_cancel_left _ hgZ
    have e2 : b / g = Y := by
      have : b / g = g * Y / g := by rw [← hY]
      rw [this]; exact Int.mul_ediv_cancel_left _ hgZ
    rw [e1, e2] at h; exact h
  refine E19_core X Y hXp hYp hcop ?_ ?_
  · apply sq_of_scaled g _ hgZ
    have : g * g * (X * (X + Y)) = a * (a + b) := by rw [hX, hY]; ring
    rw [this]; exact hf
  · apply sq_of_scaled g _ hgZ
    have : g * g * (X ^ 2 + X * Y + Y ^ 2) = a ^ 2 + b ^ 2 + a * b := by rw [hX, hY]; ring
    rw [this]; exact hc

end Erdos634.Draft.B633EF

#print axioms Erdos634.Draft.B633EF.E19_proved
