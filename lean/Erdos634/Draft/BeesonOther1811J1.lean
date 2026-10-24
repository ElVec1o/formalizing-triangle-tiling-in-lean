import Mathlib

/-!
# Beeson 1811.09723 v5, Lemma 14 (equilateral ABC, gamma = pi/3 or 2 pi/3): the finite algebraic search, core

NOTE, UNAUDITED.  Credit: Michael Beeson (1811.09723, Lemma 14, Fig. 24: the printed SageMath search; Lemmas 11, 12, 13), Laczkovich, Zhang, Herdt, Rosu, Paliy.
Formalization debt, not progress on the /goal outcomes.

What is proved here (arithmetic half only): let `a < b`, `c` be NATURAL numbers (this is the printed hypothesis "the tile is rational", used by Beeson as
`C in QQ`; it is a hypothesis here, not derived) with `c^2 = a^2 + an a b + b^2` (`an = -1`: gamma = pi/3; `an = +1`: gamma = 2 pi/3), and `(p,q,r)`
a printed cell (`r >= 2`, `p + q + r < N/6 + 2`, and `p, q >= 1` when `an = -1`) with `(p a + q b + r c)^2 = N a b` (area equation (11)).  Then the
primitive tile `(a,b,c)/gcd` lies in an explicit list `L`, provided the finite box check `BoxOK L N an` holds (`decide +kernel`).

The check is the printed one made exact: the squared quartic (13), rational roots by the rational-root theorem (divisors of the lowest and highest nonzero
coefficient of the homogenised quartic), then the UNSQUARED equation and integrality of `c` tested exactly (the printed code has no sign test).

NOT proved here: that a tiling gives the cell `(p,q,r)` with the printed bounds (Lemmas 11, 12, 13: the geometric half), and that the tile is rational.
-/

namespace Erdos634.Draft.BeesonOther1811J

/-- coefficients `f0..f4` of the homogenised quartic (13): `F(x,y) = sum f_i x^i y^(4-i)` -/
def fco (N an p q r : ℤ) : ℤ × ℤ × ℤ × ℤ × ℤ :=
  (4*r^2*(q^2) - (-q^2 - r^2)*(-q^2 - r^2),
   4*r^2*(q^2*an + 2*p*q) - 2*(-q^2 - r^2)*(N - 2*p*q - r^2*an),
   4*r^2*(q^2 + 2*p*q*an + p^2) - (2*(-q^2 - r^2)*(-p^2 - r^2) + (N - 2*p*q - r^2*an)*(N - 2*p*q - r^2*an)),
   4*r^2*(2*p*q + p^2*an) - 2*(N - 2*p*q - r^2*an)*(-p^2 - r^2),
   4*r^2*(p^2) - (-p^2 - r^2)*(-p^2 - r^2))

theorem F_eq (N an p q r x y : ℤ) :
    4*(p*x+q*y)^2*r^2*(x^2+an*x*y+y^2) - (N*x*y - (p*x+q*y)^2 - r^2*(x^2+an*x*y+y^2))^2
      = (fco N an p q r).1*y^4 + (fco N an p q r).2.1*x*y^3 + (fco N an p q r).2.2.1*x^2*y^2
        + (fco N an p q r).2.2.2.1*x^3*y + (fco N an p q r).2.2.2.2*x^4 := by
  simp only [fco]; ring

def lowC5 (f0 f1 f2 f3 f4 : ℤ) : ℤ :=
  if f0 = 0 then (if f1 = 0 then (if f2 = 0 then (if f3 = 0 then f4 else f3) else f2) else f1) else f0

def highC5 (f0 f1 f2 f3 f4 : ℤ) : ℤ :=
  if f4 = 0 then (if f3 = 0 then (if f2 = 0 then (if f1 = 0 then f0 else f1) else f2) else f3) else f4

def loC (N an p q r : ℤ) : ℤ := lowC5 (fco N an p q r).1 (fco N an p q r).2.1 (fco N an p q r).2.2.1 (fco N an p q r).2.2.2.1 (fco N an p q r).2.2.2.2
def hiC (N an p q r : ℤ) : ℤ := highC5 (fco N an p q r).1 (fco N an p q r).2.1 (fco N an p q r).2.2.1 (fco N an p q r).2.2.2.1 (fco N an p q r).2.2.2.2
def Fv (N an p q r x y : ℤ) : ℤ := (fco N an p q r).1*y^4 + (fco N an p q r).2.1*x*y^3 + (fco N an p q r).2.2.1*x^2*y^2
        + (fco N an p q r).2.2.2.1*x^3*y + (fco N an p q r).2.2.2.2*x^4

theorem rr_x (f0 f1 f2 f3 f4 x y : ℤ) (hx : 0 < x) (hc : IsCoprime x y)
    (h : f0*y^4 + f1*x*y^3 + f2*x^2*y^2 + f3*x^3*y + f4*x^4 = 0)
    (hne : lowC5 f0 f1 f2 f3 f4 ≠ 0) : x ∣ lowC5 f0 f1 f2 f3 f4 := by
  have hx0 : x ≠ 0 := hx.ne'
  have hy4 : IsCoprime x (y^4) := hc.pow_right
  have hy3 : IsCoprime x (y^3) := hc.pow_right
  have hy2 : IsCoprime x (y^2) := hc.pow_right
  unfold lowC5 at hne ⊢
  by_cases h0 : f0 = 0
  · by_cases h1 : f1 = 0
    · by_cases h2 : f2 = 0
      · by_cases h3 : f3 = 0
        · simp only [h0, h1, h2, h3, if_true] at hne ⊢
          have : x^4 * f4 = 0 := by rw [h0, h1, h2, h3] at h; linear_combination h
          have := (mul_eq_zero.mp this).resolve_left (pow_ne_zero 4 hx0)
          exact absurd this hne
        · simp only [h0, h1, h2, h3, if_true, if_false] at hne ⊢
          have hG : f3*y + f4*x = 0 := by
            have : x^3 * (f3*y + f4*x) = 0 := by rw [h0, h1, h2] at h; linear_combination h
            exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 hx0)
          have : x ∣ f3 * y := ⟨-f4, by linear_combination hG⟩
          exact hc.dvd_of_dvd_mul_right this
      · simp only [h0, h1, h2, if_true, if_false] at hne ⊢
        have hG : f2*y^2 + f3*x*y + f4*x^2 = 0 := by
          have : x^2 * (f2*y^2 + f3*x*y + f4*x^2) = 0 := by rw [h0, h1] at h; linear_combination h
          exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hx0)
        have : x ∣ f2 * y^2 := ⟨-(f3*y + f4*x), by linear_combination hG⟩
        exact hy2.dvd_of_dvd_mul_right this
    · simp only [h0, h1, if_true, if_false] at hne ⊢
      have hG : f1*y^3 + f2*x*y^2 + f3*x^2*y + f4*x^3 = 0 := by
        have : x * (f1*y^3 + f2*x*y^2 + f3*x^2*y + f4*x^3) = 0 := by rw [h0] at h; linear_combination h
        exact (mul_eq_zero.mp this).resolve_left hx0
      have : x ∣ f1 * y^3 := ⟨-(f2*y^2 + f3*x*y + f4*x^2), by linear_combination hG⟩
      exact hy3.dvd_of_dvd_mul_right this
  · simp only [h0, if_false] at hne ⊢
    have : x ∣ f0 * y^4 := ⟨-(f1*y^3 + f2*x*y^2 + f3*x^2*y + f4*x^3), by linear_combination h⟩
    exact hy4.dvd_of_dvd_mul_right this

theorem rr_y (f0 f1 f2 f3 f4 x y : ℤ) (hy : 0 < y) (hc : IsCoprime x y)
    (h : f0*y^4 + f1*x*y^3 + f2*x^2*y^2 + f3*x^3*y + f4*x^4 = 0)
    (hne : highC5 f0 f1 f2 f3 f4 ≠ 0) : y ∣ highC5 f0 f1 f2 f3 f4 := by
  have := rr_x f4 f3 f2 f1 f0 y x hy hc.symm (by linear_combination h) (by
    simpa [highC5, lowC5] using hne)
  simpa [highC5, lowC5] using this

/-- divisors by trial division -/
def divs (n : ℕ) : List ℕ := (List.range (n+1)).filter (fun d => 0 < d && n % d == 0)

theorem mem_divs {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) : d ∈ divs n := by
  unfold divs; rw [List.mem_filter, List.mem_range]
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hn
  have hle := Nat.le_of_dvd hn hd
  refine ⟨by omega, ?_⟩
  simp [hd0, Nat.mod_eq_zero_of_dvd hd]

/-- the exact cell check: every coprime `x < y` among the candidate divisors that is a root of the quartic, with `z^2 = x^2 + an x y + y^2`
and the unsquared area equation, is in the allowed list `L` -/
def CellOK (L : List (ℕ × ℕ × ℕ)) (N : ℕ) (an : ℤ) (p q r : ℕ) : Prop :=
  loC N an p q r ≠ 0 ∧ hiC N an p q r ≠ 0 ∧
  ∀ x ∈ divs (loC N an p q r).natAbs, ∀ y ∈ divs (hiC N an p q r).natAbs,
    x < y → Nat.gcd x y = 1 → Fv N an p q r x y = 0 →
    ∀ z ∈ List.range (x+y+1), (z:ℤ)^2 = (x:ℤ)^2 + an*x*y + (y:ℤ)^2 → (p*x+q*y+r*z)^2 = N*x*y → (x,y,z) ∈ L

set_option synthInstance.maxSize 4096 in
instance (L : List (ℕ × ℕ × ℕ)) (N : ℕ) (an : ℤ) (p q r : ℕ) : Decidable (CellOK L N an p q r) := by
  unfold CellOK; infer_instance

/-- the printed box of cells for `N` -/
def BoxOK (L : List (ℕ × ℕ × ℕ)) (N : ℕ) (an : ℤ) : Prop :=
  ∀ p ∈ List.range (N/6+2), ∀ q ∈ List.range (N/6+2), ∀ r ∈ List.range (N/6+2),
    2 ≤ r → p + q + r < N/6+2 → (an = -1 → 1 ≤ p ∧ 1 ≤ q) → CellOK L N an p q r

set_option synthInstance.maxSize 4096 in
instance (L : List (ℕ × ℕ × ℕ)) (N : ℕ) (an : ℤ) : Decidable (BoxOK L N an) := by
  unfold BoxOK; infer_instance

theorem zle (x y z : ℕ) (an : ℤ) (han : an = 1 ∨ an = -1) (hz2 : (z:ℤ)^2 = (x:ℤ)^2 + an*x*y + (y:ℤ)^2) :
    z ∈ List.range (x+y+1) := by
  rw [List.mem_range]
  by_contra hlt
  have hlt' : x + y + 1 ≤ z := by omega
  have h1 : ((x:ℤ)+y+1) ≤ z := by exact_mod_cast hlt'
  have hxy0 : 0 ≤ (x:ℤ)*y := by positivity
  have h0 : (0:ℤ) ≤ (x:ℤ)+y+1 := by positivity
  have h2 : ((x:ℤ)+y+1)^2 ≤ (z:ℤ)^2 := pow_le_pow_left₀ h0 h1 2
  rcases han with h | h <;> subst h <;> nlinarith

theorem cell_sound {L : List (ℕ × ℕ × ℕ)} {N : ℕ} {an : ℤ} {p q r : ℕ} (h : CellOK L N an p q r)
    {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hc : (c:ℤ)^2 = (a:ℤ)^2 + an*a*b + (b:ℤ)^2)
    (harea : (p*a+q*b+r*c)^2 = N*a*b) (han : an = 1 ∨ an = -1) :
    ∃ g x y z : ℕ, 0 < g ∧ a = x*g ∧ b = y*g ∧ c = z*g ∧ (x,y,z) ∈ L := by
  obtain ⟨hlo, hhi, hall⟩ := h
  have hg0 : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left _ ha
  obtain ⟨g, x, y, hg, hcop, hx, hy⟩ := Nat.exists_coprime' hg0
  have hx0 : 0 < x := by
    rcases Nat.eq_zero_or_pos x with h0 | h0
    · subst h0; omega
    · exact h0
  have hxy : x < y := by
    have : x * g < y * g := by omega
    exact Nat.lt_of_mul_lt_mul_right this
  have hy0 : 0 < y := by omega
  -- c = z g
  have hc2 : (c:ℤ)^2 = (g:ℤ)^2 * ((x:ℤ)^2 + an*x*y + (y:ℤ)^2) := by
    rw [hc, hx, hy]; push_cast; ring
  have hgc : (g:ℤ) ∣ c := by
    have : (g:ℤ)^2 ∣ (c:ℤ)^2 := ⟨_, hc2⟩
    exact (Int.pow_dvd_pow_iff (by norm_num)).mp this
  obtain ⟨z', hz'⟩ := hgc
  have hgpos : (0:ℤ) < g := by exact_mod_cast hg
  have hz'nn : 0 ≤ z' := by
    by_contra hneg
    push Not at hneg
    have : (g:ℤ) * z' < 0 := mul_neg_of_pos_of_neg hgpos hneg
    have : (0:ℤ) ≤ c := by positivity
    linarith
  obtain ⟨z, rfl⟩ := Int.eq_ofNat_of_zero_le hz'nn
  have hcz : c = z * g := by
    have : (c:ℤ) = (g:ℤ) * z := hz'
    have : (c:ℤ) = (z:ℤ) * g := by linarith [mul_comm (g:ℤ) z]
    exact_mod_cast this
  have hz2 : (z:ℤ)^2 = (x:ℤ)^2 + an*x*y + (y:ℤ)^2 := by
    have h1 : (g:ℤ)^2 * (z:ℤ)^2 = (g:ℤ)^2 * ((x:ℤ)^2 + an*x*y + (y:ℤ)^2) := by
      rw [← hc2, hz']; ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hgpos.ne') h1
  have hE : (p*x+q*y+r*z)^2 = N*x*y := by
    have h1 : g^2 * (p*x+q*y+r*z)^2 = g^2 * (N*x*y) := by
      have := harea
      rw [hx, hy, hcz] at this
      calc g^2 * (p*x+q*y+r*z)^2 = (p*(x*g)+q*(y*g)+r*(z*g))^2 := by ring
        _ = N*(x*g)*(y*g) := this
        _ = g^2 * (N*x*y) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity) h1
  -- quartic vanishes at (x,y)
  have hEz : (((p:ℤ)*x+q*y+r*z))^2 = N*x*y := by exact_mod_cast hE
  have hT : (N:ℤ)*x*y - ((p:ℤ)*x+q*y)^2 - (r:ℤ)^2*((x:ℤ)^2+an*x*y+(y:ℤ)^2) = 2*((p:ℤ)*x+q*y)*r*z := by
    linear_combination (-1)*hEz + (r:ℤ)^2*hz2
  have hF : 4*((p:ℤ)*x+q*y)^2*(r:ℤ)^2*((x:ℤ)^2+an*x*y+(y:ℤ)^2)
      - ((N:ℤ)*x*y - ((p:ℤ)*x+q*y)^2 - (r:ℤ)^2*((x:ℤ)^2+an*x*y+(y:ℤ)^2))^2 = 0 := by
    rw [hT]; linear_combination (-(4*((p:ℤ)*x+q*y)^2*(r:ℤ)^2))*hz2
  have hFq' : Fv N an p q r x y = 0 := by
    have := F_eq (N:ℤ) an p q r x y
    unfold Fv
    linear_combination hF - this
  have hcopZ : IsCoprime (x:ℤ) (y:ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  have hdx : (x:ℤ) ∣ loC N an p q r := rr_x _ _ _ _ _ x y (by exact_mod_cast hx0) hcopZ hFq' hlo
  have hdy : (y:ℤ) ∣ hiC N an p q r := rr_y _ _ _ _ _ x y (by exact_mod_cast hy0) hcopZ hFq' hhi
  have hxd := mem_divs (Int.natAbs_pos.mpr hlo) (Int.natCast_dvd.mp hdx)
  have hyd := mem_divs (Int.natAbs_pos.mpr hhi) (Int.natCast_dvd.mp hdy)
  have hzr := zle x y z an han hz2
  exact ⟨g, x, y, z, hg, hx, hy, hcz, hall x hxd y hyd hxy hcop hFq' z hzr hz2 hE⟩

/-- **Lemma 14, arithmetic half.**  `L` is any list for which the exact box check `BoxOK L N an` holds. -/
theorem lem14_alg {L : List (ℕ × ℕ × ℕ)} {N : ℕ} {an : ℤ} (hbox : BoxOK L N an) (han : an = 1 ∨ an = -1)
    {a b c p q r : ℕ} (ha : 0 < a) (hab : a < b) (hc : (c:ℤ)^2 = (a:ℤ)^2 + an*a*b + (b:ℤ)^2)
    (hp : an = -1 → 1 ≤ p ∧ 1 ≤ q) (hr : 2 ≤ r) (hs : p + q + r < N/6+2)
    (harea : (p*a+q*b+r*c)^2 = N*a*b) :
    ∃ g x y z : ℕ, 0 < g ∧ a = x*g ∧ b = y*g ∧ c = z*g ∧ (x,y,z) ∈ L :=
  cell_sound (hbox p (List.mem_range.mpr (by omega)) q (List.mem_range.mpr (by omega)) r
    (List.mem_range.mpr (by omega)) hr hs hp) ha hab hc harea han

/-- timing/consistency test: N = 12 has an empty box result (kernel) -/
theorem box12 : BoxOK [] 12 1 ∧ BoxOK [] 12 (-1) := by decide +kernel

#print axioms lem14_alg
#print axioms box12

end Erdos634.Draft.BeesonOther1811J
