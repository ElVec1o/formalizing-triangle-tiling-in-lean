import Mathlib
import Erdos634.Draft.B633EA

/-!
# B633EB: the descent driver and the generic step/size lemmas for the 2-isogeny descent on `E_{a,b}`

NOTE, UNAUDITED.  Credit: Beeson-Laczkovich-Zhang (statements), work item `E19_22_PROOFS_2026-10-26` (PROOFS.md, Theorem R), Fermat, Euler, Mordell, Cassels.
-/

namespace Erdos634.Draft.B633EB
open Erdos634.Draft.B633EA

/-- **Theorem R (driver).**  If a finite census settles every point of height `<= B`, and every other point with `x not in XL` has a point of
smaller height (and also not in `XL`) above it, then every rational point with `x ≠ 0` has `x ∈ XL`. -/
theorem descent (a b : ℤ) (XL : Set ℚ) (B : ℕ)
    (cen : ∀ x y, OnC a b x y → x ≠ 0 → Hh x ≤ B → x ∈ XL)
    (hroot : ∀ x, OnC a b x 0 → x ≠ 0 → x ∈ XL)
    (step : ∀ x y, OnC a b x y → x ≠ 0 → y ≠ 0 → x ∉ XL → B < Hh x →
      ∃ xQ yQ, OnC a b xQ yQ ∧ xQ ≠ 0 ∧ yQ ≠ 0 ∧ xQ ∉ XL ∧ Hh xQ < Hh x) :
    ∀ x y, OnC a b x y → x ≠ 0 → x ∈ XL := by
  suffices h : ∀ H : ℕ, ∀ x y, Hh x = H → OnC a b x y → x ≠ 0 → x ∈ XL from fun x y hxy hx => h _ x y rfl hxy hx
  intro H
  induction H using Nat.strong_induction_on with
  | _ H ih =>
    intro x y hH hxy hx
    by_contra hnot
    by_cases hB : Hh x ≤ B
    · exact hnot (cen x y hxy hx hB)
    by_cases hy : y = 0
    · subst hy; exact hnot (hroot x hxy hx)
    obtain ⟨xQ, yQ, hQ, hxQ, hyQ, hnQ, hlt⟩ := step x y hxy hx hy hnot (by omega)
    exact hnQ (ih (Hh xQ) (by omega) xQ yQ rfl hQ hxQ)

/-- the construction of `Q` from a point `P_1 = (xi^2, y1)`, given the (curve-specific) step on the partner curve `E'`
(which supplies a point `(eta^2, Y)` of `E'` with the same `phih` `x`-coordinate): a point `Q` of `E` with `x(2Q) = xi^2`. -/
theorem step_generic (a b : ℤ) (hb : b ≠ 0) (hb' : (a : ℚ) ^ 2 - 4 * b ≠ 0) (y1 ξ : ℚ) (hξ : ξ ≠ 0)
    (hP1 : OnC a b (ξ ^ 2) y1)
    (hE' : ∀ x' y' : ℚ, OnC (-2 * a) (a ^ 2 - 4 * b) x' y' → x' ≠ 0 →
      ∃ η Y : ℚ, η ≠ 0 ∧ OnC (-2 * a) (a ^ 2 - 4 * b) (η ^ 2) Y ∧ (Y / (2 * η ^ 2)) ^ 2 = (y' / (2 * x')) ^ 2) :
    ∃ xQ yQ : ℚ, OnC a b xQ yQ ∧ xQ ≠ 0 ∧ yQ ≠ 0 ∧ ξ ^ 2 = ((xQ ^ 2 - b) / (2 * yQ)) ^ 2 := by
  obtain ⟨hP', hprod⟩ := phih_pre a b y1 ξ hξ hP1
  set x' : ℚ := a + 2 * ξ ^ 2 + 2 * y1 / ξ with hx'
  have hx'ne : x' ≠ 0 := by
    intro h; rw [h, zero_mul] at hprod; exact hb' hprod.symm
  obtain ⟨η, Y, hη, hY, hyy⟩ := hE' x' _ hP' hx'ne
  have hyξ : (-2 * ξ * x' / (2 * x')) ^ 2 = ξ ^ 2 := by field_simp
  rw [hyξ] at hyy
  obtain ⟨hQ, hprodQ, hdbl⟩ := phi_pre a b η Y hη hY
  set xQ : ℚ := (η ^ 2 - a + Y / η) / 2 with hxQ
  have hxQne : xQ ≠ 0 := by
    intro h; rw [h, zero_mul] at hprodQ; exact hb (by exact_mod_cast hprodQ.symm)
  have hyQne : -η * xQ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hη) hxQne
  refine ⟨xQ, -η * xQ, hQ, hxQne, hyQne, ?_⟩
  have hratio : (xQ ^ 2 - b) / (2 * (-η * xQ)) = -(Y / (2 * η ^ 2)) := by
    rw [← neg_div, div_eq_div_iff (mul_ne_zero two_ne_zero hyQne) (mul_ne_zero two_ne_zero (pow_ne_zero 2 hη))]
    linear_combination 2 * hdbl
  rw [hratio, neg_sq, hyy]

/-- **size step**: for `Q` on `E` with `x_1 = x(2Q) = ((x_Q^2 - b)/(2 y_Q))^2 ≠ 0`, `F_a H(Q)^4 <= F_b g_0^2 H(x_1)` given the curve's lower bound `hF`. -/
theorem size_step_G (a b : ℤ) (hb : b ≠ 0) (G0 : ℕ) (hG0 : 0 < G0)
    (hgb : ∀ (m k : ℤ) (e : ℕ), 0 < e → IsCoprime m (e : ℤ) → k ^ 2 = m * (m ^ 2 + a * m * (e : ℤ) ^ 2 + b * (e : ℤ) ^ 4) →
      Int.gcd (m ^ 2 - b * (e : ℤ) ^ 4) (2 * (e : ℤ) * k) ∣ G0) (Fa Fb : ℕ)
    (hF : ∀ (m k : ℤ) (e : ℕ), 0 < e → Nat.Coprime m.natAbs e → m ≠ 0 → k ≠ 0 →
      k ^ 2 = m * (m ^ 2 + a * m * (e : ℤ) ^ 2 + b * (e : ℤ) ^ 4) →
      Fa * (max m.natAbs (e ^ 2)) ^ 4 ≤ Fb * max ((m ^ 2 - b * (e : ℤ) ^ 4).natAbs ^ 2) ((2 * (e : ℤ) * k).natAbs ^ 2))
    (xQ yQ x1 : ℚ) (hQ : OnC a b xQ yQ) (hxQ : xQ ≠ 0) (hyQ : yQ ≠ 0)
    (hx1 : x1 = ((xQ ^ 2 - b) / (2 * yQ)) ^ 2) :
    Fa * Hh xQ ^ 4 ≤ Fb * G0 ^ 2 * Hh x1 := by
  obtain ⟨m, k, e, he, hcop, hxe, hye, hk⟩ := lowest_terms a b xQ yQ hxQ hQ
  have hm : m ≠ 0 := by
    intro h; apply hxQ; rw [hxe, h]; simp
  have hk0 : k ≠ 0 := by
    intro h; apply hyQ; rw [hye, h]; simp
  have heq : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
  have hf : (2 * (e : ℤ) * k) ≠ 0 := by
    have : (e : ℤ) ≠ 0 := by exact_mod_cast he.ne'
    positivity
  have hxx : x1 = (((m ^ 2 - b * (e : ℤ) ^ 4 : ℤ) : ℚ) / ((2 * (e : ℤ) * k : ℤ) : ℚ)) ^ 2 := by
    rw [hx1, hxe, hye]
    have hk0' : (k : ℚ) ≠ 0 := by exact_mod_cast hk0
    push_cast
    congr 1
    field_simp
  have hhs := Hh_sq (m ^ 2 - b * (e : ℤ) ^ 4) (2 * (e : ℤ) * k) hf
  rw [← hxx] at hhs
  have hcopZ : IsCoprime m (e : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using hcop)
  have hg := hgb m k e he hcopZ hk
  have hgle := Nat.le_of_dvd hG0 hg
  have hH : Hh xQ = max m.natAbs (e ^ 2) := by rw [hxe]; exact Hh_pt m e he hcop
  have h1 := hF m k e he hcop hm hk0 hk
  rw [hH]
  have key : Fb * max ((m ^ 2 - b * (e : ℤ) ^ 4).natAbs ^ 2) ((2 * (e : ℤ) * k).natAbs ^ 2) ≤
      Fb * (G0 ^ 2 * Hh x1) := by
    rw [← hhs]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hgle 2))
  have := h1.trans key
  rwa [← mul_assoc] at this

/-- the size step with the coarse uniform bound `g | 4 b^2 b'` -/
theorem size_step (a b : ℤ) (hb : b ≠ 0) (hb' : a ^ 2 - 4 * b ≠ 0) (Fa Fb : ℕ)
    (hF : ∀ (m k : ℤ) (e : ℕ), 0 < e → Nat.Coprime m.natAbs e → m ≠ 0 → k ≠ 0 →
      k ^ 2 = m * (m ^ 2 + a * m * (e : ℤ) ^ 2 + b * (e : ℤ) ^ 4) →
      Fa * (max m.natAbs (e ^ 2)) ^ 4 ≤ Fb * max ((m ^ 2 - b * (e : ℤ) ^ 4).natAbs ^ 2) ((2 * (e : ℤ) * k).natAbs ^ 2))
    (xQ yQ x1 : ℚ) (hQ : OnC a b xQ yQ) (hxQ : xQ ≠ 0) (hyQ : yQ ≠ 0)
    (hx1 : x1 = ((xQ ^ 2 - b) / (2 * yQ)) ^ 2) :
    Fa * Hh xQ ^ 4 ≤ Fb * (4 * b.natAbs * (b.natAbs * (a ^ 2 - 4 * b).natAbs)) ^ 2 * Hh x1 := by
  have hG0 : 0 < 4 * b.natAbs * (b.natAbs * (a ^ 2 - 4 * b).natAbs) := by
    have := Int.natAbs_pos.mpr hb
    have := Int.natAbs_pos.mpr hb'
    positivity
  exact size_step_G a b hb _ hG0 (fun m k e he hc hk => gcd_bound a b m e k hb hc hk) Fa Fb hF xQ yQ x1 hQ hxQ hyQ hx1

/-- translation by the 2-torsion point `(0,0)` -/
theorem trans_zero (a b : ℤ) (x y : ℚ) (hx : x ≠ 0) (h : OnC a b x y) : OnC a b (b / x) (-b * y / x ^ 2) := by
  unfold OnC at h ⊢
  have key : (-(b : ℚ) * y / x ^ 2) ^ 2 - ((b / x) ^ 3 + a * (b / x) ^ 2 + b * (b / x)) =
      ((b : ℚ) ^ 2 / x ^ 4) * (y ^ 2 - (x ^ 3 + a * x ^ 2 + b * x)) := by
    field_simp
    ring
  have h0 : y ^ 2 - (x ^ 3 + a * x ^ 2 + b * x) = 0 := by linarith
  rw [h0, mul_zero] at key
  linarith

/-- translation by the 2-torsion point `(r, 0)` of `E_{-r-r', r r'}`; the new `x` is `r x` times a square -/
theorem trans_root (r r' : ℤ) (x y : ℚ) (hxr : x ≠ r) (hx : x ≠ 0) (h : OnC (-r - r') (r * r') x y) :
    OnC (-r - r') (r * r') (r * (x - r') / (x - r)) (-r * (r - r') * y / (x - r) ^ 2) ∧
      r * (x - r') / (x - r) = r * x * (y / (x * (x - r))) ^ 2 := by
  have hxr' : x - r ≠ 0 := sub_ne_zero.mpr hxr
  unfold OnC at h ⊢
  push_cast at h ⊢
  constructor
  · have key : (-(r : ℚ) * (r - r') * y / (x - r) ^ 2) ^ 2 -
        ((r * (x - r') / (x - r)) ^ 3 + (-r - r') * (r * (x - r') / (x - r)) ^ 2 + r * r' * (r * (x - r') / (x - r))) =
        ((r : ℚ) ^ 2 * (r - r') ^ 2 / (x - r) ^ 4) * (y ^ 2 - (x ^ 3 + (-r - r') * x ^ 2 + r * r' * x)) := by
      field_simp
      ring
    have h0 : y ^ 2 - (x ^ 3 + (-r - r') * x ^ 2 + r * r' * x) = 0 := by linarith
    rw [h0, mul_zero] at key
    linarith
  · have hy : y ^ 2 = x * (x - r) * (x - r') := by rw [h]; ring
    have : (y / (x * (x - r))) ^ 2 = (x - r') / (x * (x - r)) := by
      rw [div_pow, hy]; field_simp
    rw [this]; field_simp

/-- `step_generic` with a class condition `Pc` on the `x`-coordinate of the `phih`-preimage -/
theorem step_generic_P (a b : ℤ) (hb : b ≠ 0) (hb' : (a : ℚ) ^ 2 - 4 * b ≠ 0) (y1 ξ : ℚ) (hξ : ξ ≠ 0)
    (hP1 : OnC a b (ξ ^ 2) y1) (Pc : ℚ → Prop) (hPc : Pc (a + 2 * ξ ^ 2 + 2 * y1 / ξ))
    (hE' : ∀ x' y' : ℚ, OnC (-2 * a) (a ^ 2 - 4 * b) x' y' → x' ≠ 0 → Pc x' →
      ∃ η Y : ℚ, η ≠ 0 ∧ OnC (-2 * a) (a ^ 2 - 4 * b) (η ^ 2) Y ∧ (Y / (2 * η ^ 2)) ^ 2 = (y' / (2 * x')) ^ 2) :
    ∃ xQ yQ : ℚ, OnC a b xQ yQ ∧ xQ ≠ 0 ∧ yQ ≠ 0 ∧ ξ ^ 2 = ((xQ ^ 2 - b) / (2 * yQ)) ^ 2 := by
  obtain ⟨hP', hprod⟩ := phih_pre a b y1 ξ hξ hP1
  set x' : ℚ := a + 2 * ξ ^ 2 + 2 * y1 / ξ with hx'
  have hx'ne : x' ≠ 0 := by
    intro h; rw [h, zero_mul] at hprod; exact hb' hprod.symm
  obtain ⟨η, Y, hη, hY, hyy⟩ := hE' x' _ hP' hx'ne hPc
  have hyξ : (-2 * ξ * x' / (2 * x')) ^ 2 = ξ ^ 2 := by field_simp
  rw [hyξ] at hyy
  obtain ⟨hQ, hprodQ, hdbl⟩ := phi_pre a b η Y hη hY
  set xQ : ℚ := (η ^ 2 - a + Y / η) / 2 with hxQ
  have hxQne : xQ ≠ 0 := by
    intro h; rw [h, zero_mul] at hprodQ; exact hb (by exact_mod_cast hprodQ.symm)
  have hyQne : -η * xQ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hη) hxQne
  refine ⟨xQ, -η * xQ, hQ, hxQne, hyQne, ?_⟩
  have hratio : (xQ ^ 2 - b) / (2 * (-η * xQ)) = -(Y / (2 * η ^ 2)) := by
    rw [← neg_div, div_eq_div_iff (mul_ne_zero two_ne_zero hyQne) (mul_ne_zero two_ne_zero (pow_ne_zero 2 hη))]
    linear_combination 2 * hdbl
  rw [hratio, neg_sq, hyy]

end Erdos634.Draft.B633EB
