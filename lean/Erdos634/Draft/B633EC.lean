import Mathlib
import Erdos634.Draft.B633EB

/-!
# B633EC: E22 (Prop 22 of Beeson-Laczkovich-Zhang) by 2-isogeny descent on `E_{6,-3} : y^2 = x (x^2 + 6x - 3)` (partner `E_{-12,48}`)

NOTE, UNAUDITED.  Credit: Beeson-Laczkovich-Zhang (Prop 22), work item `E19_22_PROOFS_2026-10-26` (PROOFS.md CT22), Fermat, Euler, Mordell, Cassels.
-/

namespace Erdos634.Draft.B633EC
open Erdos634.Draft.B633EA Erdos634.Draft.B633EB

/-! ### finite congruence kills -/

theorem kill_m1 (M e N : ℤ) (hg : ¬ (3 ∣ M ∧ 3 ∣ e)) : N ^ 2 ≠ -M ^ 4 + 6 * M ^ 2 * e ^ 2 + 3 * e ^ 4 := by
  intro h
  have key : ∀ M e N : ZMod 9, ¬ (3 ∣ M.val ∧ 3 ∣ e.val) → N ^ 2 ≠ -M ^ 4 + 6 * M ^ 2 * e ^ 2 + 3 * e ^ 4 := by decide
  refine key (M : ZMod 9) (e : ZMod 9) (N : ZMod 9) ?_ ?_
  · rintro ⟨h1, h2⟩
    apply hg
    have a1 := ZMod.val_intCast (n := 9) M
    have a2 := ZMod.val_intCast (n := 9) e
    constructor <;> omega
  · have := congrArg (Int.cast : ℤ → ZMod 9) h
    push_cast at this
    exact this

theorem kill_3 (M e N : ℤ) (hg : ¬ 3 ∣ e) : N ^ 2 ≠ 3 * M ^ 4 + 6 * M ^ 2 * e ^ 2 - e ^ 4 := by
  intro h
  have key : ∀ M e N : ZMod 3, e ≠ 0 → N ^ 2 ≠ 3 * M ^ 4 + 6 * M ^ 2 * e ^ 2 - e ^ 4 := by decide
  refine key (M : ZMod 3) (e : ZMod 3) (N : ZMod 3) ?_ ?_
  · intro h0
    apply hg
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd e 3).mp h0
  · have := congrArg (Int.cast : ℤ → ZMod 3) h
    push_cast at this
    exact this

theorem kill_2 (M e N : ℤ) (hg : ¬ (3 ∣ M ∧ 3 ∣ e)) : N ^ 2 ≠ 2 * M ^ 4 - 12 * M ^ 2 * e ^ 2 + 24 * e ^ 4 := by
  intro h
  have key : ∀ M e N : ZMod 9, ¬ (3 ∣ M.val ∧ 3 ∣ e.val) → N ^ 2 ≠ 2 * M ^ 4 - 12 * M ^ 2 * e ^ 2 + 24 * e ^ 4 := by decide
  refine key (M : ZMod 9) (e : ZMod 9) (N : ZMod 9) ?_ ?_
  · rintro ⟨h1, h2⟩
    apply hg
    have a1 := ZMod.val_intCast (n := 9) M
    have a2 := ZMod.val_intCast (n := 9) e
    constructor <;> omega
  · have := congrArg (Int.cast : ℤ → ZMod 9) h
    push_cast at this
    exact this

theorem kill_6 (M e N : ℤ) (hg : ¬ 3 ∣ e) : N ^ 2 ≠ 6 * M ^ 4 - 12 * M ^ 2 * e ^ 2 + 8 * e ^ 4 := by
  intro h
  have key : ∀ M e N : ZMod 3, e ≠ 0 → N ^ 2 ≠ 6 * M ^ 4 - 12 * M ^ 2 * e ^ 2 + 8 * e ^ 4 := by decide
  refine key (M : ZMod 3) (e : ZMod 3) (N : ZMod 3) ?_ ?_
  · intro h0
    apply hg
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd e 3).mp h0
  · have := congrArg (Int.cast : ℤ → ZMod 3) h
    push_cast at this
    exact this

theorem not_dvd3_of_coprime {M e : ℤ} (h : IsCoprime M e) : ¬ (3 ∣ M ∧ 3 ∣ e) := by
  rintro ⟨h1, h2⟩
  have := h.isUnit_of_dvd' h1 h2
  rw [Int.isUnit_iff] at this
  omega

theorem not_dvd3_of_coprime3 {e : ℤ} (h : IsCoprime 3 e) : ¬ 3 ∣ e := by
  intro h2
  have := h.isUnit_of_dvd' (dvd_refl (3 : ℤ)) h2
  rw [Int.isUnit_iff] at this
  omega

theorem d_cases3 (d b1 : ℤ) (h : (-3 : ℤ) = d * b1) : d = 1 ∨ d = -1 ∨ d = 3 ∨ d = -3 := by
  have h1 : d ∣ -3 := ⟨b1, h⟩
  have h2 : d.natAbs ∣ 3 := by simpa using Int.natAbs_dvd_natAbs.mpr h1
  rcases (Nat.dvd_prime Nat.prime_three).mp h2 with h3 | h3 <;> omega

theorem d_cases48 (d b1 : ℤ) (hsq : Squarefree d) (h : (48 : ℤ) = d * b1) :
    d = 1 ∨ d = -1 ∨ d = 2 ∨ d = -2 ∨ d = 3 ∨ d = -3 ∨ d = 6 ∨ d = -6 := by
  have h1 : d ∣ 48 := ⟨b1, h⟩
  have h2 : d.natAbs ∣ 48 := by simpa using Int.natAbs_dvd_natAbs.mpr h1
  have h3 : Squarefree d.natAbs := Int.squarefree_natAbs.mpr hsq
  have key : ∀ n ∈ Nat.divisors 48, Squarefree n → n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 6 := by decide +kernel
  have := key d.natAbs (Nat.mem_divisors.mpr ⟨h2, by norm_num⟩) h3
  omega

theorem coprimeM {m M e d : ℤ} (hcop : IsCoprime m e) (hmd : m = d * M ^ 2) : IsCoprime M e :=
  hcop.of_isCoprime_of_dvd_left ⟨d * M, by rw [hmd]; ring⟩

/-- Step 1 on `E_{6,-3}`: a point `P_1 = (xi^2, y1)` obtained from `P` by the identity or the translation by `T = (0,0)` -/
theorem class_E (x y : ℚ) (h : OnC 6 (-3) x y) (hx : x ≠ 0) :
    ∃ y1 ξ : ℚ, ξ ≠ 0 ∧ OnC 6 (-3) (ξ ^ 2) y1 ∧ Hh (ξ ^ 2) ≤ 3 * Hh x ∧ (ξ ^ 2 = x ∨ ξ ^ 2 = -3 / x) := by
  obtain ⟨m, k, e, he, hcop, hxe, hye, hk⟩ := lowest_terms 6 (-3) x y hx h
  have hcopZ : IsCoprime m (e : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using hcop)
  have hm : m ≠ 0 := by intro h0; apply hx; rw [hxe, h0]; simp
  have heq : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
  obtain ⟨d, M, N, b1, hsq, hmd, hM, hb, hcd, hN⟩ := class_decomp 6 (-3) m e k (by norm_num) hcopZ hm hk
  have hMq : (M : ℚ) ≠ 0 := by exact_mod_cast hM
  have hHx : Hh x = max m.natAbs (e ^ 2) := by rw [hxe]; exact Hh_pt m e he hcop
  rcases d_cases3 d b1 hb with rfl | rfl | rfl | rfl
  · have hxx : ((M : ℚ) / e) ^ 2 = x := by rw [hxe, hmd]; push_cast; field_simp
    refine ⟨y, (M : ℚ) / e, div_ne_zero hMq heq, by rw [hxx]; exact h, ?_, Or.inl hxx⟩
    rw [hxx]; omega
  · exfalso
    have hb1 : b1 = 3 := by linarith
    subst hb1
    exact kill_m1 M e N (not_dvd3_of_coprime (coprimeM hcopZ hmd)) (by rw [hN]; ring)
  · exfalso
    have hb1 : b1 = -1 := by linarith
    subst hb1
    exact kill_3 M e N (not_dvd3_of_coprime3 hcd) (by rw [hN]; ring)
  · have hxne : x ≠ 0 := hx
    have hmq : (m : ℚ) = -3 * (M : ℚ) ^ 2 := by rw [hmd]; push_cast; ring
    have hxx : ((e : ℚ) / M) ^ 2 = -3 / x := by
      rw [hxe, hmq]; field_simp
    have hP := trans_zero 6 (-3) x y hx h
    refine ⟨-(-3 : ℤ) * y / x ^ 2, (e : ℚ) / M, div_ne_zero heq hMq, ?_, ?_, Or.inr hxx⟩
    · rw [hxx]; push_cast at hP ⊢; exact hP
    · have e1 : ((e : ℚ) / M) ^ 2 = (((-3 * (e : ℤ) ^ 2 : ℤ) : ℚ)) / (m : ℚ) := by
        rw [hmq]; push_cast; field_simp
      rw [e1]
      have h1 := Hh_div_le (-3 * (e : ℤ) ^ 2) m hm
      have h2 : (-3 * (e : ℤ) ^ 2).natAbs = 3 * e ^ 2 := by
        rw [Int.natAbs_mul, Int.natAbs_pow]; simp
      rw [h2] at h1
      rw [hHx]
      generalize e ^ 2 = E2 at *
      omega

theorem not_dvd3_of_coprime6 {e : ℤ} (h : IsCoprime 6 e) : ¬ 3 ∣ e := by
  intro h2
  have := h.isUnit_of_dvd' (by norm_num : (3 : ℤ) ∣ 6) h2
  rw [Int.isUnit_iff] at this
  omega

/-- Step 2 on the partner `E_{-12,48}`: a point `(eta^2, Y)` with the same `phih`-image `x`-coordinate -/
theorem class_E' (x y : ℚ) (h : OnC (-12) 48 x y) (hx : x ≠ 0) :
    ∃ η Y : ℚ, η ≠ 0 ∧ OnC (-12) 48 (η ^ 2) Y ∧ (Y / (2 * η ^ 2)) ^ 2 = (y / (2 * x)) ^ 2 := by
  obtain ⟨m, k, e, he, hcop, hxe, hye, hk⟩ := lowest_terms (-12) 48 x y hx h
  have hcopZ : IsCoprime m (e : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using hcop)
  have hm : m ≠ 0 := by intro h0; apply hx; rw [hxe, h0]; simp
  have heq : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
  obtain ⟨d, M, N, b1, hsq, hmd, hM, hb, hcd, hN⟩ := class_decomp (-12) 48 m e k (by norm_num) hcopZ hm hk
  have hMq : (M : ℚ) ≠ 0 := by exact_mod_cast hM
  have hM4 : 0 < M ^ 4 := by positivity
  have hX1 : 0 ≤ M ^ 2 * (e : ℤ) ^ 2 := by positivity
  have hX2 : 0 ≤ (e : ℤ) ^ 4 := by positivity
  rcases d_cases48 d b1 hsq hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hxx : ((M : ℚ) / e) ^ 2 = x := by rw [hxe, hmd]; push_cast; field_simp
    refine ⟨(M : ℚ) / e, y, div_ne_zero hMq heq, by rw [hxx]; exact h, by rw [hxx]⟩
  · exfalso
    have hb1 : b1 = -48 := by linarith
    subst hb1
    nlinarith [sq_nonneg N]
  · exfalso
    have hb1 : b1 = 24 := by linarith
    subst hb1
    exact kill_2 M e N (not_dvd3_of_coprime (coprimeM hcopZ hmd)) (by rw [hN]; ring)
  · exfalso
    have hb1 : b1 = -24 := by linarith
    subst hb1
    nlinarith [sq_nonneg N]
  · have hb1 : b1 = 16 := by linarith
    subst hb1
    have hmq : (m : ℚ) = 3 * (M : ℚ) ^ 2 := by rw [hmd]; push_cast; ring
    have hη2 : (4 * (e : ℚ) / M) ^ 2 = 48 / x := by rw [hxe, hmq]; field_simp; ring
    have hP := trans_zero (-12) 48 x y hx h
    refine ⟨4 * (e : ℚ) / M, -48 * y / x ^ 2, div_ne_zero (mul_ne_zero (by norm_num) heq) hMq, ?_, ?_⟩
    · rw [hη2]; push_cast at hP ⊢; exact hP
    · rw [hη2]; field_simp
  · exfalso
    have hb1 : b1 = -16 := by linarith
    subst hb1
    nlinarith [sq_nonneg N]
  · exfalso
    have hb1 : b1 = 8 := by linarith
    subst hb1
    exact kill_6 M e N (not_dvd3_of_coprime6 hcd) (by rw [hN]; ring)
  · exfalso
    have hb1 : b1 = -8 := by linarith
    subst hb1
    nlinarith [sq_nonneg N]

/-! ### census (all points of height `<= 207`) -/

theorem census22_table : ∀ e ∈ Finset.Icc (1 : ℕ) 14, ∀ m ∈ Finset.Icc (-207 : ℤ) 207, m ≠ 0 → Nat.Coprime m.natAbs e →
    Int.sqrt (m * (m ^ 2 + 6 * m * (e : ℤ) ^ 2 + (-3) * (e : ℤ) ^ 4)) * Int.sqrt (m * (m ^ 2 + 6 * m * (e : ℤ) ^ 2 + (-3) * (e : ℤ) ^ 4)) =
      m * (m ^ 2 + 6 * m * (e : ℤ) ^ 2 + (-3) * (e : ℤ) ^ 4) → e = 1 ∧ (m = 1 ∨ m = -3) := by
  decide +kernel

theorem census22 (x y : ℚ) (h : OnC 6 (-3) x y) (hx : x ≠ 0) (hH : Hh x ≤ 207) : x = 1 ∨ x = -3 := by
  obtain ⟨m, k, e, he, hcop, hxe, hye, hk⟩ := lowest_terms 6 (-3) x y hx h
  have hm : m ≠ 0 := by intro h0; apply hx; rw [hxe, h0]; simp
  have hHx : Hh x = max m.natAbs (e ^ 2) := by rw [hxe]; exact Hh_pt m e he hcop
  rw [hHx] at hH
  have h1 : m.natAbs ≤ 207 := le_trans (le_max_left _ _) hH
  have h2 : e ^ 2 ≤ 207 := le_trans (le_max_right _ _) hH
  have he14 : e ≤ 14 := by nlinarith
  have hsq : Int.sqrt (m * (m ^ 2 + 6 * m * (e : ℤ) ^ 2 + (-3) * (e : ℤ) ^ 4)) *
      Int.sqrt (m * (m ^ 2 + 6 * m * (e : ℤ) ^ 2 + (-3) * (e : ℤ) ^ 4)) =
      m * (m ^ 2 + 6 * m * (e : ℤ) ^ 2 + (-3) * (e : ℤ) ^ 4) := by
    rw [← hk, show k ^ 2 = k * k by ring, Int.sqrt_eq]
    have := Int.natAbs_mul_self' k
    exact_mod_cast this
  obtain ⟨he1, hm1⟩ := census22_table e (Finset.mem_Icc.mpr ⟨he, he14⟩) m (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hm hcop hsq
  subst he1
  rcases hm1 with rfl | rfl
  · left; rw [hxe]; norm_num
  · right; rw [hxe]; norm_num

theorem root22 (x : ℚ) (h : OnC 6 (-3) x 0) (hx : x ≠ 0) : False := by
  unfold OnC at h
  push_cast at h
  have h1 : (x + 3) ^ 2 = 12 := by
    have : x * (x ^ 2 + 6 * x - 3) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hx
    · linarith
  have : IsSquare (12 : ℚ) := ⟨x + 3, by rw [← sq]; exact h1.symm⟩
  have h2 : IsSquare ((12 : ℕ) : ℚ) := by exact_mod_cast this
  rw [Rat.isSquare_natCast_iff] at h2
  revert h2; decide +kernel

theorem hF22 : ∀ (m k : ℤ) (e : ℕ), 0 < e → Nat.Coprime m.natAbs e → m ≠ 0 → k ≠ 0 →
    k ^ 2 = m * (m ^ 2 + 6 * m * (e : ℤ) ^ 2 + (-3) * (e : ℤ) ^ 4) →
    1 * (max m.natAbs (e ^ 2)) ^ 4 ≤ 1 * max ((m ^ 2 - (-3) * (e : ℤ) ^ 4).natAbs ^ 2) ((2 * (e : ℤ) * k).natAbs ^ 2) := by
  intro m k e he hcop hm hk0 hk
  have hn : (m ^ 2 - (-3) * (e : ℤ) ^ 4).natAbs = m.natAbs ^ 2 + 3 * e ^ 4 := by
    have : (m ^ 2 - (-3) * (e : ℤ) ^ 4) = ((m.natAbs ^ 2 + 3 * e ^ 4 : ℕ) : ℤ) := by
      push_cast; rw [sq_abs]; ring
    rw [this, Int.natAbs_natCast]
  rw [hn, one_mul, one_mul]
  refine le_trans ?_ (le_max_left _ _)
  generalize m.natAbs = A
  rcases le_total A (e ^ 2) with h | h
  · rw [max_eq_right h]
    nlinarith [Nat.zero_le (A ^ 2), Nat.zero_le (e ^ 4)]
  · rw [max_eq_left h]
    nlinarith [Nat.zero_le (A ^ 2), Nat.zero_le (e ^ 4)]

theorem step22 (x y : ℚ) (h : OnC 6 (-3) x y) (hx : x ≠ 0) (hy : y ≠ 0) (hXL : ¬ (x = 1 ∨ x = -3)) (hB : 207 < Hh x) :
    ∃ xQ yQ : ℚ, OnC 6 (-3) xQ yQ ∧ xQ ≠ 0 ∧ yQ ≠ 0 ∧ ¬ (xQ = 1 ∨ xQ = -3) ∧ Hh xQ < Hh x := by
  obtain ⟨y1, ξ, hξ, hP1, hH1, hrel⟩ := class_E x y h hx
  have hE' : ∀ x' y' : ℚ, OnC (-2 * 6) (6 ^ 2 - 4 * (-3)) x' y' → x' ≠ 0 →
      ∃ η Y : ℚ, η ≠ 0 ∧ OnC (-2 * 6) (6 ^ 2 - 4 * (-3)) (η ^ 2) Y ∧ (Y / (2 * η ^ 2)) ^ 2 = (y' / (2 * x')) ^ 2 := by
    intro x' y' h' hne
    have e1 : (-2 * 6 : ℤ) = -12 := by norm_num
    have e2 : (6 ^ 2 - 4 * (-3) : ℤ) = 48 := by norm_num
    rw [e1, e2] at h' ⊢
    exact class_E' x' y' h' hne
  obtain ⟨xQ, yQ, hQ, hxQ, hyQ, hd⟩ := step_generic 6 (-3) (by norm_num) (by norm_num) y1 ξ hξ hP1 hE'
  have hsz := size_step 6 (-3) (by norm_num) (by norm_num) 1 1 hF22 xQ yQ (ξ ^ 2) hQ hxQ hyQ hd
  refine ⟨xQ, yQ, hQ, hxQ, hyQ, ?_, ?_⟩
  · -- closure: x_Q in {1, -3} forces x in {1, -3}
    intro hq
    apply hXL
    have hQ' := hQ
    unfold OnC at hQ'
    push_cast at hQ'
    have hξ2 : ξ ^ 2 = 1 := by
      rw [hd]
      rcases hq with rfl | rfl
      · have : yQ ^ 2 = 4 := by linarith
        field_simp; push_cast; nlinarith
      · have : yQ ^ 2 = 36 := by linarith
        field_simp; push_cast; nlinarith
    rcases hrel with hr | hr
    · left; rw [← hr]; exact hξ2
    · right
      rw [hξ2] at hr
      field_simp at hr
      linarith
  · by_contra hlt
    push Not at hlt
    have hG : (4 * (-3 : ℤ).natAbs * ((-3 : ℤ).natAbs * ((6 : ℤ) ^ 2 - 4 * (-3)).natAbs)) = 1728 := by norm_num
    rw [hG] at hsz
    have hHx : Hh x ^ 4 ≤ Hh xQ ^ 4 := Nat.pow_le_pow_left hlt 4
    have h3 : Hh x ^ 4 ≤ 1728 ^ 2 * (3 * Hh x) := by
      calc Hh x ^ 4 ≤ Hh xQ ^ 4 := hHx
        _ = 1 * Hh xQ ^ 4 := (one_mul _).symm
        _ ≤ 1 * 1728 ^ 2 * Hh (ξ ^ 2) := hsz
        _ ≤ 1 * 1728 ^ 2 * (3 * Hh x) := Nat.mul_le_mul_left _ hH1
        _ = 1728 ^ 2 * (3 * Hh x) := by ring
    have h4 : 208 ^ 3 ≤ Hh x ^ 3 := Nat.pow_le_pow_left hB 3
    have h5 : Hh x ^ 4 = Hh x * Hh x ^ 3 := by ring
    nlinarith [Nat.zero_le (Hh x)]

theorem CT22 : ∀ x y : ℚ, OnC 6 (-3) x y → x ≠ 0 → x = 1 ∨ x = -3 := by
  intro x y h hx
  have := descent 6 (-3) {x | x = 1 ∨ x = -3} 207 (fun x y h hx hH => census22 x y h hx hH)
    (fun x h hx => (root22 x h hx).elim)
    (fun x y h hx hy hnot hB => step22 x y h hx hy hnot hB) x y h hx
  exact this

/-- **E22** (Prop 22 of Beeson-Laczkovich-Zhang) exactly as in `B633ND.E22`. -/
theorem E22_proved : ∀ t s : ℚ, t ≠ 0 → t ≠ 1 → t ≠ -1 / 3 → (3 * t ^ 2 - 6 * t - 1) / ((t - 1) * (3 * t + 1)) ≠ s ^ 2 := by
  intro t s h0 h1 h2 heq
  have hv : t - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hu : 3 * t + 1 ≠ 0 := by
    intro h; apply h2; linarith
  have hs2 : s ^ 2 * ((t - 1) * (3 * t + 1)) = 3 * t ^ 2 - 6 * t - 1 := by
    rw [← heq]; field_simp
  have hP : OnC 6 (-3) (-(3 * t + 1) / (t - 1)) (2 * s * (3 * t + 1) / (t - 1)) := by
    unfold OnC
    push_cast
    have key : (2 * s * (3 * t + 1) / (t - 1)) ^ 2 - ((-(3 * t + 1) / (t - 1)) ^ 3 + 6 * (-(3 * t + 1) / (t - 1)) ^ 2 +
        (-3) * (-(3 * t + 1) / (t - 1))) =
        (4 * (3 * t + 1) / (t - 1) ^ 3) * (s ^ 2 * ((t - 1) * (3 * t + 1)) - (3 * t ^ 2 - 6 * t - 1)) := by
      field_simp; ring
    rw [hs2, sub_self, mul_zero] at key
    linarith
  have hx : -(3 * t + 1) / (t - 1) ≠ 0 := div_ne_zero (neg_ne_zero.mpr hu) hv
  rcases CT22 _ _ hP hx with h | h
  · field_simp at h; apply h0; linarith
  · field_simp at h; linarith

end Erdos634.Draft.B633EC

#print axioms Erdos634.Draft.B633EC.E22_proved
#print axioms Erdos634.Draft.B633EC.CT22
