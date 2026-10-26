import Mathlib
import Erdos634.Draft.B633EC

/-!
# B633ED: E20 (Prop 20 of Beeson-Laczkovich-Zhang) by 2-isogeny descent on `E_{-5,6} : y^2 = x (x-2)(x-3)` (partner `E_{10,1}`)

NOTE, UNAUDITED.  Credit: Beeson-Laczkovich-Zhang (Prop 20), work item `E19_22_PROOFS_2026-10-26` (PROOFS.md CT20), Fermat, Euler, Mordell, Cassels.
-/

namespace Erdos634.Draft.B633ED
open Erdos634.Draft.B633EA Erdos634.Draft.B633EB Erdos634.Draft.B633EC

theorem kill_E' (M e N : ℤ) (hg : ¬ (3 ∣ M ∧ 3 ∣ e)) : N ^ 2 ≠ -M ^ 4 + 10 * M ^ 2 * e ^ 2 - e ^ 4 := by
  intro h
  have key : ∀ M e N : ZMod 3, ¬ (M = 0 ∧ e = 0) → N ^ 2 ≠ -M ^ 4 + 10 * M ^ 2 * e ^ 2 - e ^ 4 := by decide
  refine key (M : ZMod 3) (e : ZMod 3) (N : ZMod 3) ?_ ?_
  · rintro ⟨h1, h2⟩
    exact hg ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd M 3).mp h1, (ZMod.intCast_zmod_eq_zero_iff_dvd e 3).mp h2⟩
  · have := congrArg (Int.cast : ℤ → ZMod 3) h
    push_cast at this
    exact this

theorem d_cases6 (d b1 : ℤ) (h : (6 : ℤ) = d * b1) :
    d = 1 ∨ d = -1 ∨ d = 2 ∨ d = -2 ∨ d = 3 ∨ d = -3 ∨ d = 6 ∨ d = -6 := by
  have h1 : d ∣ 6 := ⟨b1, h⟩
  have h2 : d.natAbs ∣ 6 := by simpa using Int.natAbs_dvd_natAbs.mpr h1
  have key : ∀ n ∈ Nat.divisors 6, n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 6 := by decide
  have := key d.natAbs (Nat.mem_divisors.mpr ⟨h2, by norm_num⟩)
  omega

theorem hh_frac (p q m : ℤ) (e : ℕ) (K : ℕ) (he : 0 < e) (hcop : Nat.Coprime m.natAbs e) (hq : q ≠ 0)
    (hpb : p.natAbs ≤ K * max m.natAbs (e ^ 2)) (hqb : q.natAbs ≤ K * max m.natAbs (e ^ 2)) :
    Hh ((p : ℚ) / q) ≤ K * Hh ((m : ℚ) / (e : ℚ) ^ 2) := by
  rw [Hh_pt m e he hcop]
  exact (Hh_div_le p q hq).trans (max_le hpb hqb)

theorem Hh_mobius (x : ℚ) (m : ℤ) (e : ℕ) (he : 0 < e) (hcop : Nat.Coprime m.natAbs e) (hxe : x = (m : ℚ) / (e : ℚ) ^ 2)
    (r r' : ℤ) (K : ℕ) (hxr : x ≠ r)
    (hp : (r * (m - r' * ((e ^ 2 : ℕ) : ℤ))).natAbs ≤ K * max m.natAbs (e ^ 2))
    (hq : (m - r * ((e ^ 2 : ℕ) : ℤ)).natAbs ≤ K * max m.natAbs (e ^ 2)) :
    Hh (r * (x - r') / (x - r)) ≤ K * Hh x := by
  have heq : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
  have hq0 : (m - r * ((e ^ 2 : ℕ) : ℤ)) ≠ 0 := by
    intro h0
    have : (m : ℚ) - r * (e : ℚ) ^ 2 = 0 := by exact_mod_cast (by push_cast at h0; exact h0 : (m : ℤ) - r * (e : ℤ) ^ 2 = 0)
    apply hxr
    rw [hxe]
    field_simp
    linarith
  have hfr : (r : ℚ) * (x - r') / (x - r) = ((r * (m - r' * ((e ^ 2 : ℕ) : ℤ)) : ℤ) : ℚ) / ((m - r * ((e ^ 2 : ℕ) : ℤ) : ℤ) : ℚ) := by
    have hxr' : x - r ≠ 0 := sub_ne_zero.mpr hxr
    push_cast
    rw [hxe] at hxr' ⊢
    have : (m : ℚ) / (e : ℚ) ^ 2 - r ≠ 0 := hxr'
    have h5 : (m : ℚ) - r * (e : ℚ) ^ 2 ≠ 0 := by
      intro h0; apply this; field_simp; linarith
    field_simp
  rw [hfr, hxe]
  exact hh_frac _ _ m e K he hcop hq0 hp hq |>.trans (le_refl _)

theorem class_E20 (x y : ℚ) (h : OnC (-5) 6 x y) (hx : x ≠ 0) (hy : y ≠ 0) (h2 : x ≠ 2) (h3 : x ≠ 3) :
    ∃ y1 ξ : ℚ, ξ ≠ 0 ∧ OnC (-5) 6 (ξ ^ 2) y1 ∧ Hh (ξ ^ 2) ≤ 9 * Hh x := by
  obtain ⟨m, k, e, he, hcop, hxe, hye, hk⟩ := lowest_terms (-5) 6 x y hx h
  have hcopZ : IsCoprime m (e : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using hcop)
  have hm : m ≠ 0 := by intro h0; apply hx; rw [hxe, h0]; simp
  have heq : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
  obtain ⟨d, M, N, b1, hsq, hmd, hM, hb, hcd, hN⟩ := class_decomp (-5) 6 m e k (by norm_num) hcopZ hm hk
  have hMq : (M : ℚ) ≠ 0 := by exact_mod_cast hM
  have hM4 : 0 < M ^ 4 := by positivity
  have hX1 : 0 ≤ M ^ 2 * (e : ℤ) ^ 2 := by positivity
  have hX2 : 0 ≤ (e : ℤ) ^ 4 := by positivity
  have hHx : Hh x = max m.natAbs (e ^ 2) := by rw [hxe]; exact Hh_pt m e he hcop
  have hx2 : x - 2 ≠ 0 := sub_ne_zero.mpr h2
  have hx3 : x - 3 ≠ 0 := sub_ne_zero.mpr h3
  rcases d_cases6 d b1 hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hxx : ((M : ℚ) / e) ^ 2 = x := by rw [hxe, hmd]; push_cast; field_simp
    refine ⟨y, (M : ℚ) / e, div_ne_zero hMq heq, by rw [hxx]; exact h, ?_⟩
    rw [hxx]; omega
  · exfalso
    have hb1 : b1 = -6 := by linarith
    subst hb1
    nlinarith [sq_nonneg N]
  · -- d = 2: translation by (2,0)
    have hb1 : b1 = 3 := by linarith
    subst hb1
    have hxM : x = 2 * ((M : ℚ) / e) ^ 2 := by rw [hxe, hmd]; push_cast; field_simp
    have e1 : (-(2 : ℤ) - 3) = -5 := by norm_num
    have e2 : ((2 : ℤ) * 3) = 6 := by norm_num
    have h' : OnC (-(2 : ℤ) - 3) (2 * 3) x y := by rw [e1, e2]; exact h
    obtain ⟨hO, hsq'⟩ := trans_root 2 3 x y (by exact_mod_cast h2) hx h'
    rw [e1, e2] at hO
    have hz : y / (x * (x - ((2 : ℤ) : ℚ))) ≠ 0 := div_ne_zero hy (mul_ne_zero hx (by push_cast; exact hx2))
    have key : ∀ zz : ℚ, (2 * ((M : ℚ) / e) * zz) ^ 2 = ((2 : ℤ) : ℚ) * x * zz ^ 2 := by
      intro zz; rw [hxM]; push_cast; ring
    have hξ : (2 * ((M : ℚ) / e) * (y / (x * (x - ((2 : ℤ) : ℚ))))) ^ 2 = ((2 : ℤ) : ℚ) * (x - ((3 : ℤ) : ℚ)) / (x - ((2 : ℤ) : ℚ)) := by
      rw [key, ← hsq']
    refine ⟨_, 2 * ((M : ℚ) / e) * (y / (x * (x - ((2 : ℤ) : ℚ)))), mul_ne_zero (mul_ne_zero two_ne_zero (div_ne_zero hMq heq)) hz,
      by rw [hξ]; exact hO, ?_⟩
    rw [hξ]
    refine Hh_mobius x m e he hcop hxe 2 3 9 (by exact_mod_cast h2) ?_ ?_
    · generalize e ^ 2 = E2; omega
    · generalize e ^ 2 = E2; omega
  · exfalso
    have hb1 : b1 = -3 := by linarith
    subst hb1
    nlinarith [sq_nonneg N]
  · -- d = 3: translation by (3,0)
    have hb1 : b1 = 2 := by linarith
    subst hb1
    have hxM : x = 3 * ((M : ℚ) / e) ^ 2 := by rw [hxe, hmd]; push_cast; field_simp
    have e1 : (-(3 : ℤ) - 2) = -5 := by norm_num
    have e2 : ((3 : ℤ) * 2) = 6 := by norm_num
    have h' : OnC (-(3 : ℤ) - 2) (3 * 2) x y := by rw [e1, e2]; exact h
    obtain ⟨hO, hsq'⟩ := trans_root 3 2 x y (by exact_mod_cast h3) hx h'
    rw [e1, e2] at hO
    have hz : y / (x * (x - ((3 : ℤ) : ℚ))) ≠ 0 := div_ne_zero hy (mul_ne_zero hx (by push_cast; exact hx3))
    have key : ∀ zz : ℚ, (3 * ((M : ℚ) / e) * zz) ^ 2 = ((3 : ℤ) : ℚ) * x * zz ^ 2 := by
      intro zz; rw [hxM]; push_cast; ring
    have hξ : (3 * ((M : ℚ) / e) * (y / (x * (x - ((3 : ℤ) : ℚ))))) ^ 2 = ((3 : ℤ) : ℚ) * (x - ((2 : ℤ) : ℚ)) / (x - ((3 : ℤ) : ℚ)) := by
      rw [key, ← hsq']
    refine ⟨_, 3 * ((M : ℚ) / e) * (y / (x * (x - ((3 : ℤ) : ℚ)))), mul_ne_zero (mul_ne_zero (by norm_num) (div_ne_zero hMq heq)) hz,
      by rw [hξ]; exact hO, ?_⟩
    rw [hξ]
    refine Hh_mobius x m e he hcop hxe 3 2 9 (by exact_mod_cast h3) ?_ ?_
    · generalize e ^ 2 = E2; omega
    · generalize e ^ 2 = E2; omega
  · exfalso
    have hb1 : b1 = -2 := by linarith
    subst hb1
    nlinarith [sq_nonneg N]
  · -- d = 6: translation by (0,0)
    have hb1 : b1 = 1 := by linarith
    subst hb1
    have hmq : (m : ℚ) = 6 * (M : ℚ) ^ 2 := by rw [hmd]; push_cast; ring
    have hxx : ((e : ℚ) / M) ^ 2 = 6 / x := by rw [hxe, hmq]; field_simp
    have hP := trans_zero (-5) 6 x y hx h
    refine ⟨-(6 : ℤ) * y / x ^ 2, (e : ℚ) / M, div_ne_zero heq hMq, ?_, ?_⟩
    · rw [hxx]; push_cast at hP ⊢; exact hP
    · rw [hxx]
      have hfr : (6 : ℚ) / x = (((6 * ((e ^ 2 : ℕ) : ℤ)) : ℤ) : ℚ) / (m : ℚ) := by
        rw [hxe]; push_cast; field_simp
      rw [hfr, hxe]
      refine (hh_frac _ _ m e 9 he hcop hm ?_ ?_).trans (by rw [Hh_pt m e he hcop])
      · generalize e ^ 2 = E2; omega
      · generalize e ^ 2 = E2; omega
  · exfalso
    have hb1 : b1 = -1 := by linarith
    subst hb1
    nlinarith [sq_nonneg N]

theorem class_E20' (x y : ℚ) (h : OnC 10 1 x y) (hx : x ≠ 0) :
    ∃ η Y : ℚ, η ≠ 0 ∧ OnC 10 1 (η ^ 2) Y ∧ (Y / (2 * η ^ 2)) ^ 2 = (y / (2 * x)) ^ 2 := by
  obtain ⟨m, k, e, he, hcop, hxe, hye, hk⟩ := lowest_terms 10 1 x y hx h
  have hcopZ : IsCoprime m (e : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using hcop)
  have hm : m ≠ 0 := by intro h0; apply hx; rw [hxe, h0]; simp
  have heq : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
  obtain ⟨d, M, N, b1, hsq, hmd, hM, hb, hcd, hN⟩ := class_decomp 10 1 m e k (by norm_num) hcopZ hm hk
  have hMq : (M : ℚ) ≠ 0 := by exact_mod_cast hM
  have hd : d = 1 ∨ d = -1 := by
    have h1 : d.natAbs * b1.natAbs = 1 := by
      have := congrArg Int.natAbs hb
      rw [Int.natAbs_mul] at this
      simpa using this.symm
    have : d.natAbs = 1 := Nat.eq_one_of_mul_eq_one_right h1
    omega
  rcases hd with rfl | rfl
  · have hxx : ((M : ℚ) / e) ^ 2 = x := by rw [hxe, hmd]; push_cast; field_simp
    exact ⟨(M : ℚ) / e, y, div_ne_zero hMq heq, by rw [hxx]; exact h, by rw [hxx]⟩
  · exfalso
    have hb1 : b1 = -1 := by linarith
    subst hb1
    exact kill_E' M e N (not_dvd3_of_coprime (coprimeM hcopZ hmd)) (by rw [hN]; ring)

theorem census20_table : ∀ e ∈ Finset.Icc (1 : ℕ) 10, ∀ m ∈ Finset.Icc (-118 : ℤ) 118, m ≠ 0 → Nat.Coprime m.natAbs e →
    Int.sqrt (m * (m ^ 2 + (-5) * m * (e : ℤ) ^ 2 + 6 * (e : ℤ) ^ 4)) * Int.sqrt (m * (m ^ 2 + (-5) * m * (e : ℤ) ^ 2 + 6 * (e : ℤ) ^ 4)) =
      m * (m ^ 2 + (-5) * m * (e : ℤ) ^ 2 + 6 * (e : ℤ) ^ 4) → e = 1 ∧ (m = 2 ∨ m = 3) := by
  decide +kernel

theorem census20 (x y : ℚ) (h : OnC (-5) 6 x y) (hx : x ≠ 0) (hH : Hh x ≤ 118) : x = 2 ∨ x = 3 := by
  obtain ⟨m, k, e, he, hcop, hxe, hye, hk⟩ := lowest_terms (-5) 6 x y hx h
  have hm : m ≠ 0 := by intro h0; apply hx; rw [hxe, h0]; simp
  have hHx : Hh x = max m.natAbs (e ^ 2) := by rw [hxe]; exact Hh_pt m e he hcop
  rw [hHx] at hH
  have h1 : m.natAbs ≤ 118 := le_trans (le_max_left _ _) hH
  have h2 : e ^ 2 ≤ 118 := le_trans (le_max_right _ _) hH
  have he10 : e ≤ 10 := by nlinarith
  have hsq : Int.sqrt (m * (m ^ 2 + (-5) * m * (e : ℤ) ^ 2 + 6 * (e : ℤ) ^ 4)) *
      Int.sqrt (m * (m ^ 2 + (-5) * m * (e : ℤ) ^ 2 + 6 * (e : ℤ) ^ 4)) =
      m * (m ^ 2 + (-5) * m * (e : ℤ) ^ 2 + 6 * (e : ℤ) ^ 4) := by
    rw [← hk, show k ^ 2 = k * k by ring, Int.sqrt_eq]
    have := Int.natAbs_mul_self' k
    exact_mod_cast this
  obtain ⟨he1, hm1⟩ := census20_table e (Finset.mem_Icc.mpr ⟨he, he10⟩) m (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hm hcop hsq
  subst he1
  rcases hm1 with rfl | rfl
  · left; rw [hxe]; norm_num
  · right; rw [hxe]; norm_num

theorem root20 (x : ℚ) (h : OnC (-5) 6 x 0) (hx : x ≠ 0) : x = 2 ∨ x = 3 := by
  unfold OnC at h
  push_cast at h
  have : x * ((x - 2) * (x - 3)) = 0 := by linarith
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd h0 hx
  · rcases mul_eq_zero.mp h0 with h1 | h1
    · left; linarith
    · right; linarith

theorem hF20 : ∀ (m k : ℤ) (e : ℕ), 0 < e → Nat.Coprime m.natAbs e → m ≠ 0 → k ≠ 0 →
    k ^ 2 = m * (m ^ 2 + (-5) * m * (e : ℤ) ^ 2 + 6 * (e : ℤ) ^ 4) →
    1 * (max m.natAbs (e ^ 2)) ^ 4 ≤ 9 * max ((m ^ 2 - 6 * (e : ℤ) ^ 4).natAbs ^ 2) ((2 * (e : ℤ) * k).natAbs ^ 2) := by
  intro m k e he hcop hm hk0 hk
  set E : ℤ := (e : ℤ) ^ 2 with hE
  have hE0 : 0 < E := by positivity
  have hpos : 0 < m * ((m - 2 * E) * (m - 3 * E)) := by
    have h1 : 0 < k ^ 2 := by positivity
    have h2 : k ^ 2 = m * ((m - 2 * E) * (m - 3 * E)) := by rw [hk, hE]; ring
    linarith
  have hmpos : 0 < m := by
    by_contra hneg
    push Not at hneg
    have hm' : m < 0 := lt_of_le_of_ne hneg hm
    nlinarith [mul_pos_of_neg_of_neg (by linarith : m - 2 * E < 0) (by linarith : m - 3 * E < 0)]
  have hrng : m < 2 * E ∨ 3 * E < m := by
    by_contra hh
    push Not at hh
    obtain ⟨h1, h2⟩ := hh
    nlinarith [mul_nonneg (by linarith : 0 ≤ m - 2 * E) (by linarith : 0 ≤ 3 * E - m)]
  have hTz : (((max m.natAbs (e ^ 2) : ℕ)) : ℤ) = max m E := by
    rw [Nat.cast_max, hE]; push_cast
    rw [abs_of_pos hmpos]
  have hnz : (((m ^ 2 - 6 * (e : ℤ) ^ 4).natAbs ^ 2 : ℕ) : ℤ) = (m ^ 2 - 6 * E ^ 2) ^ 2 := by
    push_cast; rw [sq_abs, hE]; ring
  have key : (max m E) ^ 4 ≤ 9 * (m ^ 2 - 6 * E ^ 2) ^ 2 := by
    rcases hrng with hA | hB
    · have hmax : max m E ≤ 2 * E := max_le (by linarith) (by linarith)
      have h4 : (max m E) ^ 4 ≤ (2 * E) ^ 4 := pow_le_pow_left₀ (le_trans hE0.le (le_max_right _ _)) hmax 4
      have hn : m ^ 2 - 6 * E ^ 2 < -2 * E ^ 2 := by nlinarith
      have hn2 : 4 * E ^ 4 ≤ (m ^ 2 - 6 * E ^ 2) ^ 2 := by nlinarith [sq_nonneg E]
      nlinarith [sq_nonneg E, pow_pos hE0 4]
    · have hmax : max m E = m := max_eq_left (by linarith)
      rw [hmax]
      have hn : m ^ 2 < 3 * (m ^ 2 - 6 * E ^ 2) := by nlinarith
      have hn0 : 0 < m ^ 2 := by positivity
      nlinarith [sq_nonneg (m ^ 2), sq_nonneg (m ^ 2 - 6 * E ^ 2)]
  have hnat : (max m.natAbs (e ^ 2)) ^ 4 ≤ 9 * (m ^ 2 - 6 * (e : ℤ) ^ 4).natAbs ^ 2 := by
    have h := key
    rw [← hTz, ← hnz] at h
    exact_mod_cast h
  rw [one_mul]
  exact hnat.trans (Nat.mul_le_mul_left 9 (le_max_left _ _))

theorem step20 (x y : ℚ) (h : OnC (-5) 6 x y) (hx : x ≠ 0) (hy : y ≠ 0) (hXL : ¬ (x = 2 ∨ x = 3)) (hB : 118 < Hh x) :
    ∃ xQ yQ : ℚ, OnC (-5) 6 xQ yQ ∧ xQ ≠ 0 ∧ yQ ≠ 0 ∧ ¬ (xQ = 2 ∨ xQ = 3) ∧ Hh xQ < Hh x := by
  push Not at hXL
  obtain ⟨y1, ξ, hξ, hP1, hH1⟩ := class_E20 x y h hx hy hXL.1 hXL.2
  have hE' : ∀ x' y' : ℚ, OnC (-2 * -5) ((-5) ^ 2 - 4 * 6) x' y' → x' ≠ 0 →
      ∃ η Y : ℚ, η ≠ 0 ∧ OnC (-2 * -5) ((-5) ^ 2 - 4 * 6) (η ^ 2) Y ∧ (Y / (2 * η ^ 2)) ^ 2 = (y' / (2 * x')) ^ 2 := by
    intro x' y' h' hne
    have e1 : (-2 * -5 : ℤ) = 10 := by norm_num
    have e2 : ((-5) ^ 2 - 4 * 6 : ℤ) = 1 := by norm_num
    rw [e1, e2] at h' ⊢
    exact class_E20' x' y' h' hne
  obtain ⟨xQ, yQ, hQ, hxQ, hyQ, hd⟩ := step_generic (-5) 6 (by norm_num) (by norm_num) y1 ξ hξ hP1 hE'
  have hsz := size_step (-5) 6 (by norm_num) (by norm_num) 1 9 hF20 xQ yQ (ξ ^ 2) hQ hxQ hyQ hd
  refine ⟨xQ, yQ, hQ, hxQ, hyQ, ?_, ?_⟩
  · intro hq
    apply hyQ
    have hQ' := hQ
    unfold OnC at hQ'
    push_cast at hQ'
    have : yQ ^ 2 = 0 := by rcases hq with rfl | rfl <;> linarith
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  · by_contra hlt
    push Not at hlt
    have hG : (4 * (6 : ℤ).natAbs * ((6 : ℤ).natAbs * ((-5 : ℤ) ^ 2 - 4 * 6).natAbs)) = 144 := by norm_num
    rw [hG] at hsz
    have hHx : Hh x ^ 4 ≤ Hh xQ ^ 4 := Nat.pow_le_pow_left hlt 4
    have h3 : Hh x ^ 4 ≤ 9 * 144 ^ 2 * (9 * Hh x) := by
      calc Hh x ^ 4 ≤ Hh xQ ^ 4 := hHx
        _ = 1 * Hh xQ ^ 4 := (one_mul _).symm
        _ ≤ 9 * 144 ^ 2 * Hh (ξ ^ 2) := hsz
        _ ≤ 9 * 144 ^ 2 * (9 * Hh x) := Nat.mul_le_mul_left _ hH1
    have h4 : 119 ^ 3 ≤ Hh x ^ 3 := Nat.pow_le_pow_left hB 3
    have h5 : Hh x ^ 4 = Hh x * Hh x ^ 3 := by ring
    nlinarith [Nat.zero_le (Hh x)]

theorem CT20 : ∀ x y : ℚ, OnC (-5) 6 x y → x ≠ 0 → x = 2 ∨ x = 3 := by
  intro x y h hx
  exact descent (-5) 6 {x | x = 2 ∨ x = 3} 118 (fun x y h hx hH => census20 x y h hx hH)
    (fun x h hx => root20 x h hx) (fun x y h hx hy hnot hB => step20 x y h hx hy hnot hB) x y h hx

/-- **E20** (Prop 20 of Beeson-Laczkovich-Zhang) exactly as in `B633ND.E20`. -/
theorem E20_proved : ∀ t s : ℚ, (t ^ 2 - 2) * (t ^ 2 - 3) ≠ s ^ 2 := by
  intro t s heq
  have hnsq : ∀ n : ℕ, ¬ IsSquare n → ∀ t : ℚ, t ^ 2 ≠ n := by
    intro n hn t ht
    apply hn
    have : IsSquare (n : ℚ) := ⟨t, by rw [← sq]; exact ht.symm⟩
    exact Rat.isSquare_natCast_iff.mp this
  have h2 : ¬ IsSquare (2 : ℕ) := by decide +kernel
  have h3 : ¬ IsSquare (3 : ℕ) := by decide +kernel
  have h6 : ¬ IsSquare (6 : ℕ) := by decide +kernel
  by_cases ht : t = 0
  · subst ht
    have : (6 : ℚ) = s ^ 2 := by linarith
    exact hnsq 6 h6 s (by rw [← this]; norm_num)
  have hP : OnC (-5) 6 (t ^ 2) (t * s) := by
    unfold OnC; push_cast
    have : (t * s) ^ 2 = t ^ 2 * s ^ 2 := by ring
    rw [this, ← heq]; ring
  rcases CT20 _ _ hP (pow_ne_zero 2 ht) with h | h
  · exact hnsq 2 h2 t (by rw [h]; norm_num)
  · exact hnsq 3 h3 t (by rw [h]; norm_num)

end Erdos634.Draft.B633ED

#print axioms Erdos634.Draft.B633ED.E20_proved
