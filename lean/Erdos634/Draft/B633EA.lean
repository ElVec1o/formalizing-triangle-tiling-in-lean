import Mathlib

/-!
# B633EA: generic layer for the 2-isogeny descent on `E_{a,b} : y^2 = x^3 + a x^2 + b x` (Props 19-22 of Beeson-Laczkovich-Zhang)

NOTE, UNAUDITED.  Credit: Beeson-Laczkovich-Zhang (the statements), the work item `E19_22_PROOFS_2026-10-26` (PROOFS.md: the elementary descent proofs), Fermat, Euler, Mordell, Cassels.
Formalization debt, not progress on the /goal outcomes.  Pure number theory, no geometry.
-/

namespace Erdos634.Draft.B633EA

/-- the point `(x, y)` lies on `E_{a,b}` -/
def OnC (a b : ℤ) (x y : ℚ) : Prop := y ^ 2 = x ^ 3 + a * x ^ 2 + b * x

/-- naive height of the `x`-coordinate -/
def Hh (x : ℚ) : ℕ := max x.num.natAbs x.den

/-- **G1 (lowest terms).**  A rational point with `x ≠ 0` is `(m/e^2, k/e^3)` with `gcd(m, e) = 1`. -/
theorem lowest_terms (a b : ℤ) (x y : ℚ) (hx : x ≠ 0) (h : OnC a b x y) :
    ∃ (m k : ℤ) (e : ℕ), 0 < e ∧ Nat.Coprime m.natAbs e ∧ x = m / (e : ℚ) ^ 2 ∧ y = k / (e : ℚ) ^ 3 ∧
      k ^ 2 = m * (m ^ 2 + a * m * (e : ℤ) ^ 2 + b * (e : ℤ) ^ 4) := by
  have hD : 0 < x.den := x.den_pos
  have hs : 0 < y.den := y.den_pos
  set m : ℤ := x.num with hm
  set D : ℕ := x.den with hDdef
  set r : ℤ := y.num with hr
  set s : ℕ := y.den with hsdef
  have hxe : x = (m : ℚ) / D := (Rat.num_div_den x).symm
  have hye : y = (r : ℚ) / s := (Rat.num_div_den y).symm
  have hDq : (D : ℚ) ≠ 0 := by positivity
  have hsq : (s : ℚ) ≠ 0 := by positivity
  have hcopx : Nat.Coprime m.natAbs D := x.reduced
  have hcopy : Nat.Coprime r.natAbs s := y.reduced
  -- the integer equation r^2 D^3 = s^2 c
  have key : (r : ℤ) ^ 2 * (D : ℤ) ^ 3 = (s : ℤ) ^ 2 * (m ^ 3 + a * m ^ 2 * D + b * m * D ^ 2) := by
    have h' := h
    unfold OnC at h'
    rw [hxe, hye] at h'
    field_simp at h'
    have : ((r : ℚ) ^ 2 * (D : ℚ) ^ 3 : ℚ) = (s : ℚ) ^ 2 * (m ^ 3 + a * m ^ 2 * D + b * m * D ^ 2) := by
      linear_combination h'
    exact_mod_cast this
  set c : ℤ := m ^ 3 + a * m ^ 2 * D + b * m * D ^ 2 with hc
  have hcopmD : IsCoprime m (D : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd, Int.natAbs_natCast] using hcopx
  have hcopc : IsCoprime c (D : ℤ) := by
    have h3 : IsCoprime (m ^ 3) (D : ℤ) := hcopmD.pow_left
    have : c = m ^ 3 + (D : ℤ) * (a * m ^ 2 + b * m * D) := by rw [hc]; ring
    rw [this]
    exact h3.add_mul_left_left _
  have hcoprs : IsCoprime r (s : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd, Int.natAbs_natCast] using hcopy
  -- D^3 | s^2
  have h1 : (D : ℤ) ^ 3 ∣ (s : ℤ) ^ 2 := by
    have : (D : ℤ) ^ 3 ∣ (s : ℤ) ^ 2 * c := ⟨r ^ 2, by rw [← key]; ring⟩
    exact (hcopc.symm.pow_left (m := 3)).dvd_of_dvd_mul_right this
  -- s^2 | D^3
  have h2 : (s : ℤ) ^ 2 ∣ (D : ℤ) ^ 3 := by
    have : (s : ℤ) ^ 2 ∣ r ^ 2 * (D : ℤ) ^ 3 := ⟨c, by rw [key]⟩
    exact ((hcoprs.symm.pow_left (m := 2)).pow_right (n := 2) |>.symm.symm |> fun hh => by
      exact (IsCoprime.dvd_of_dvd_mul_left (by simpa using hcoprs.symm.pow (m := 2) (n := 2)) this))
  have hs2Z : (s : ℤ) ^ 2 = (D : ℤ) ^ 3 := Int.dvd_antisymm (by positivity) (by positivity) h2 h1
  have hs2 : s ^ 2 = D ^ 3 := by exact_mod_cast hs2Z
  have hDs : D ∣ s := by
    have : D ^ 2 ∣ s ^ 2 := ⟨D, by rw [hs2]; ring⟩
    exact (Nat.pow_dvd_pow_iff (by norm_num)).mp this
  obtain ⟨t, ht⟩ := hDs
  have htD : t ^ 2 = D := by
    have : D ^ 2 * t ^ 2 = D ^ 2 * D := by
      calc D ^ 2 * t ^ 2 = (D * t) ^ 2 := by ring
        _ = s ^ 2 := by rw [← ht]
        _ = D ^ 2 * D := by rw [hs2]; ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity) this
  have hs3 : s = t ^ 3 := by rw [ht, ← htD]; ring
  have htpos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · rw [h0] at htD; simp at htD; omega
    · exact h0
  refine ⟨m, r, t, htpos, ?_, ?_, ?_, ?_⟩
  · rw [← htD] at hcopx
    exact Nat.Coprime.coprime_dvd_right (dvd_pow_self t (by norm_num)) hcopx
  · rw [hxe, ← htD]; push_cast; ring
  · rw [hye, hs3]; push_cast; ring
  · have hD3 : (D : ℤ) ^ 3 ≠ 0 := by positivity
    have : r ^ 2 * (D : ℤ) ^ 3 = c * (D : ℤ) ^ 3 := by rw [key, hs2Z]; ring
    have h4 : r ^ 2 = c := mul_right_cancel₀ hD3 this
    rw [h4, hc, ← htD]; push_cast; ring

/-- **G2 (class).**  `m = d M^2` with `d` squarefree (signed), and `N^2 = d M^4 + a M^2 e^2 + (b/d) e^4`. -/
theorem class_decomp (a b m e k : ℤ) (hb : b ≠ 0) (hcop : IsCoprime m e) (hm : m ≠ 0)
    (hk : k ^ 2 = m * (m ^ 2 + a * m * e ^ 2 + b * e ^ 4)) :
    ∃ d M N b1 : ℤ, Squarefree d ∧ m = d * M ^ 2 ∧ M ≠ 0 ∧ b = d * b1 ∧ IsCoprime d e ∧
      N ^ 2 = d * M ^ 4 + a * M ^ 2 * e ^ 2 + b1 * e ^ 4 := by
  obtain ⟨d0, M0, hM0, hsq0⟩ := Nat.sq_mul_squarefree m.natAbs
  set d : ℤ := m.sign * (d0 : ℤ) with hd
  have hdabs : d.natAbs = d0 := by
    rw [hd, Int.natAbs_mul, Int.natAbs_natCast]
    have : m.sign.natAbs = 1 := by
      rcases lt_or_gt_of_ne hm with h | h
      · rw [Int.sign_eq_neg_one_of_neg h]; rfl
      · rw [Int.sign_eq_one_of_pos h]; rfl
    rw [this, one_mul]
  have hdsq : Squarefree d := Int.squarefree_natAbs.mp (by rw [hdabs]; exact hsq0)
  set M : ℤ := (M0 : ℤ) with hMdef
  have hmd : m = d * M ^ 2 := by
    have h1 : m = m.sign * (m.natAbs : ℤ) := (Int.sign_mul_natAbs m).symm
    have h2 : (m.natAbs : ℤ) = (M0 : ℤ) ^ 2 * d0 := by exact_mod_cast hM0.symm
    calc m = m.sign * (m.natAbs : ℤ) := h1
      _ = d * M ^ 2 := by rw [h2, hd, hMdef]; ring
  have hM0ne : M ≠ 0 := by
    intro h; apply hm; rw [hmd, h]; ring
  have hdne : d ≠ 0 := by
    intro h; apply hm; rw [hmd, h]; ring
  set n1 : ℤ := m ^ 2 + a * m * e ^ 2 + b * e ^ 4 with hn1
  -- M | k
  have hMk : M ∣ k := by
    have : M ^ 2 ∣ k ^ 2 := ⟨d * n1, by rw [hk, hmd]; ring⟩
    exact (Int.pow_dvd_pow_iff (by norm_num)).mp this
  obtain ⟨k1, hk1⟩ := hMk
  have hk1sq : k1 ^ 2 = d * n1 := by
    have : M ^ 2 * k1 ^ 2 = M ^ 2 * (d * n1) := by
      calc M ^ 2 * k1 ^ 2 = k ^ 2 := by rw [hk1]; ring
        _ = m * n1 := hk
        _ = M ^ 2 * (d * n1) := by rw [hmd]; ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hM0ne) this
  have hdk1 : d ∣ k1 := by
    have : d ∣ k1 ^ 2 := ⟨n1, hk1sq⟩
    exact (hdsq.dvd_pow_iff_dvd (by norm_num)).mp this
  obtain ⟨k2, hk2⟩ := hdk1
  have hn1eq : n1 = d * k2 ^ 2 := by
    have : d * (d * k2 ^ 2) = d * n1 := by
      calc d * (d * k2 ^ 2) = k1 ^ 2 := by rw [hk2]; ring
        _ = d * n1 := hk1sq
    exact (mul_left_cancel₀ hdne this).symm
  have hcd : IsCoprime d e := hcop.of_isCoprime_of_dvd_left ⟨M ^ 2, by rw [hmd]⟩
  have hdb : d ∣ b := by
    have h1 : d ∣ b * e ^ 4 := by
      have : b * e ^ 4 = d * k2 ^ 2 - d ^ 2 * M ^ 4 - a * d * M ^ 2 * e ^ 2 := by
        have := hn1eq
        rw [hn1, hmd] at this
        linear_combination this
      rw [this]
      exact dvd_sub (dvd_sub (dvd_mul_right _ _) ⟨d * M ^ 4, by ring⟩) ⟨a * M ^ 2 * e ^ 2, by ring⟩
    exact (hcd.pow_right (n := 4)).dvd_of_dvd_mul_right h1
  obtain ⟨b1, hb1⟩ := hdb
  refine ⟨d, M, k2, b1, hdsq, hmd, hM0ne, hb1, hcd, ?_⟩
  have := hn1eq
  rw [hn1, hmd, hb1] at this
  have h5 : d * k2 ^ 2 = d * (d * M ^ 4 + a * M ^ 2 * e ^ 2 + b1 * e ^ 4) := by linear_combination (-1 : ℤ) * this
  exact mul_left_cancel₀ hdne h5

/-! ### the two isogeny preimage formulas (explicit, no group law) -/

/-- **G4** (`phih`-preimage): from a point `(xi^2, y1)` of `E_{a,b}` a point of `E_{-2a, a^2-4b}`. -/
theorem phih_pre (a b : ℤ) (y1 ξ : ℚ) (hξ : ξ ≠ 0) (h : OnC a b (ξ ^ 2) y1) :
    OnC (-2 * a) (a ^ 2 - 4 * b) (a + 2 * ξ ^ 2 + 2 * y1 / ξ) (-2 * ξ * (a + 2 * ξ ^ 2 + 2 * y1 / ξ)) ∧
      (a + 2 * ξ ^ 2 + 2 * y1 / ξ) * (a + 2 * ξ ^ 2 - 2 * y1 / ξ) = (a : ℚ) ^ 2 - 4 * b := by
  unfold OnC at h ⊢
  push_cast at h ⊢
  constructor
  · have key : (-2 * ξ * (a + 2 * ξ ^ 2 + 2 * y1 / ξ)) ^ 2 -
        ((a + 2 * ξ ^ 2 + 2 * y1 / ξ) ^ 3 + (-2 * a) * (a + 2 * ξ ^ 2 + 2 * y1 / ξ) ^ 2 +
          (a ^ 2 - 4 * b) * (a + 2 * ξ ^ 2 + 2 * y1 / ξ)) =
        (-4 * (a * ξ + 2 * ξ ^ 3 + 2 * y1) / ξ ^ 3) * (y1 ^ 2 - ((ξ ^ 2) ^ 3 + a * (ξ ^ 2) ^ 2 + b * ξ ^ 2)) := by
      field_simp; ring
    have h0 : y1 ^ 2 - ((ξ ^ 2) ^ 3 + a * (ξ ^ 2) ^ 2 + b * ξ ^ 2) = 0 := by linarith
    rw [h0, mul_zero] at key
    linarith
  · have : (a + 2 * ξ ^ 2 + 2 * y1 / ξ) * (a + 2 * ξ ^ 2 - 2 * y1 / ξ) - ((a : ℚ) ^ 2 - 4 * b) =
        (-4 / ξ ^ 2) * (y1 ^ 2 - ((ξ ^ 2) ^ 3 + a * (ξ ^ 2) ^ 2 + b * ξ ^ 2)) := by
      field_simp; ring
    have h0 : y1 ^ 2 - ((ξ ^ 2) ^ 3 + a * (ξ ^ 2) ^ 2 + b * ξ ^ 2) = 0 := by linarith
    rw [h0, mul_zero] at this
    linarith

/-- **G5** (`phi`-preimage): from a point `(eta^2, Y)` of `E_{-2a, a^2-4b}` a point `Q` of `E_{a,b}` with `x_Q ≠ 0`,
and the doubling relation `(x_Q^2 - b) eta^2 = Y y_Q`. -/
theorem phi_pre (a b : ℤ) (η Y : ℚ) (hη : η ≠ 0) (h : OnC (-2 * a) (a ^ 2 - 4 * b) (η ^ 2) Y) :
    OnC a b ((η ^ 2 - a + Y / η) / 2) (-η * ((η ^ 2 - a + Y / η) / 2)) ∧
      ((η ^ 2 - a + Y / η) / 2) * ((η ^ 2 - a - Y / η) / 2) = b ∧
      (((η ^ 2 - a + Y / η) / 2) ^ 2 - b) * η ^ 2 = -Y * (-η * ((η ^ 2 - a + Y / η) / 2)) := by
  unfold OnC at h ⊢
  push_cast at h ⊢
  have h0 : Y ^ 2 - ((η ^ 2) ^ 3 + (-2 * a) * (η ^ 2) ^ 2 + (a ^ 2 - 4 * b) * η ^ 2) = 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have key : (-η * ((η ^ 2 - a + Y / η) / 2)) ^ 2 - (((η ^ 2 - a + Y / η) / 2) ^ 3 + a * ((η ^ 2 - a + Y / η) / 2) ^ 2 +
        b * ((η ^ 2 - a + Y / η) / 2)) =
        ((-Y + a * η - η ^ 3) / (8 * η ^ 3)) * (Y ^ 2 - ((η ^ 2) ^ 3 + (-2 * a) * (η ^ 2) ^ 2 + (a ^ 2 - 4 * b) * η ^ 2)) := by
      field_simp; ring
    rw [h0, mul_zero] at key
    linarith
  · have key : ((η ^ 2 - a + Y / η) / 2) * ((η ^ 2 - a - Y / η) / 2) - b =
        (-1 / (4 * η ^ 2)) * (Y ^ 2 - ((η ^ 2) ^ 3 + (-2 * a) * (η ^ 2) ^ 2 + (a ^ 2 - 4 * b) * η ^ 2)) := by
      field_simp; ring
    rw [h0, mul_zero] at key
    linarith
  · have key : (((η ^ 2 - a + Y / η) / 2) ^ 2 - b) * η ^ 2 - (-Y * (-η * ((η ^ 2 - a + Y / η) / 2))) =
        (-1 / 4) * (Y ^ 2 - ((η ^ 2) ^ 3 + (-2 * a) * (η ^ 2) ^ 2 + (a ^ 2 - 4 * b) * η ^ 2)) := by
      field_simp; ring
    rw [h0, mul_zero] at key
    linarith

/-! ### heights -/

theorem Hh_pt (m : ℤ) (e : ℕ) (he : 0 < e) (hc : Nat.Coprime m.natAbs e) : Hh ((m : ℚ) / (e : ℚ) ^ 2) = max m.natAbs (e ^ 2) := by
  have hpos : (0 : ℤ) < ((e : ℤ) ^ 2) := by positivity
  have hcop : Nat.Coprime m.natAbs (((e : ℤ) ^ 2).natAbs) := by
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    exact Nat.Coprime.pow_right 2 hc
  have h1 := Rat.num_div_eq_of_coprime hpos hcop
  have h2 := Rat.den_div_eq_of_coprime hpos hcop
  have e1 : ((m : ℚ) / (e : ℚ) ^ 2) = ((m : ℤ) : ℚ) / (((e : ℤ) ^ 2 : ℤ) : ℚ) := by push_cast; rfl
  rw [e1]
  unfold Hh
  rw [h1]
  have h3 : (((m : ℚ) / (((e : ℤ) ^ 2 : ℤ) : ℚ)).den : ℤ) = (e : ℤ) ^ 2 := h2
  have h4 : (((m : ℚ) / (((e : ℤ) ^ 2 : ℤ) : ℚ)).den : ℕ) = e ^ 2 := by exact_mod_cast h3
  rw [h4]

theorem Hh_div_le (p q : ℤ) (hq : q ≠ 0) : Hh ((p : ℚ) / q) ≤ max p.natAbs q.natAbs := by
  have e1 : ((p : ℚ) / q) = Rat.divInt p q := (Rat.divInt_eq_div p q).symm
  unfold Hh
  rw [e1]
  apply max_le_max
  · by_cases hp : p = 0
    · simp [hp]
    · exact Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd p hq) hp
  · exact Int.natAbs_le_of_dvd_ne_zero (Rat.den_dvd p q) hq

/-- exact height of `(n/f)^2` after cancelling `g = gcd(n,f)` -/
theorem Hh_sq (n f : ℤ) (hf : f ≠ 0) :
    (Int.gcd n f) ^ 2 * Hh (((n : ℚ) / f) ^ 2) = max (n.natAbs ^ 2) (f.natAbs ^ 2) := by
  have hg : 0 < Int.gcd n f := Int.gcd_pos_of_ne_zero_right n hf
  obtain ⟨n1, hn1⟩ := Int.gcd_dvd_left (a := n) (b := f)
  obtain ⟨f1, hf1⟩ := Int.gcd_dvd_right (a := n) (b := f)
  set g : ℕ := Int.gcd n f with hgdef
  have hgZ : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have hcop : IsCoprime n1 f1 := by
    have : Int.gcd n1 f1 = 1 := by
      have h := Int.gcd_div_gcd_div_gcd (i := n) (j := f) hg
      have e1 : n / (g : ℤ) = n1 := by rw [hn1]; exact Int.mul_ediv_cancel_left _ hgZ
      have e2 : f / (g : ℤ) = f1 := by rw [hf1]; exact Int.mul_ediv_cancel_left _ hgZ
      rw [e1, e2] at h; exact h
    exact Int.isCoprime_iff_gcd_eq_one.mpr this
  have hf1ne : f1 ≠ 0 := by intro h; apply hf; rw [hf1, h]; ring
  have hx : ((n : ℚ) / f) ^ 2 = ((n1 ^ 2 : ℤ) : ℚ) / ((f1 ^ 2 : ℤ) : ℚ) := by
    have hg' : (g : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
    rw [hn1, hf1]; push_cast
    have : (f1 : ℚ) ≠ 0 := by exact_mod_cast hf1ne
    field_simp
  have hpos : (0 : ℤ) < f1 ^ 2 := by positivity
  have hcop2 : Nat.Coprime (n1 ^ 2).natAbs (f1 ^ 2).natAbs := by
    rw [Int.natAbs_pow, Int.natAbs_pow]
    exact Nat.Coprime.pow _ _ (Int.isCoprime_iff_gcd_eq_one.mp hcop)
  have h1 := Rat.num_div_eq_of_coprime hpos hcop2
  have h2 := Rat.den_div_eq_of_coprime hpos hcop2
  rw [hx]
  unfold Hh
  rw [h1]
  have h4 : (((n1 ^ 2 : ℤ) : ℚ) / ((f1 ^ 2 : ℤ) : ℚ)).den = f1.natAbs ^ 2 := by
    have : ((((n1 ^ 2 : ℤ) : ℚ) / ((f1 ^ 2 : ℤ) : ℚ)).den : ℤ) = f1 ^ 2 := h2
    have h5 : ((((n1 ^ 2 : ℤ) : ℚ) / ((f1 ^ 2 : ℤ) : ℚ)).den : ℤ) = ((f1.natAbs ^ 2 : ℕ) : ℤ) := by
      rw [this]; push_cast; exact (sq_abs f1).symm
    exact_mod_cast h5
  rw [h4, Int.natAbs_pow]
  have hn : n.natAbs = g * n1.natAbs := by rw [hn1, Int.natAbs_mul, Int.natAbs_natCast]
  have hf' : f.natAbs = g * f1.natAbs := by rw [hf1, Int.natAbs_mul, Int.natAbs_natCast]
  rw [hn, hf']
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.mul_max_mul_left]

/-! ### the coarse uniform bound on `g = gcd(n, 2ek)` -/

theorem gcd_bound (a b m e k : ℤ) (hb : b ≠ 0) (hcop : IsCoprime m e)
    (hk : k ^ 2 = m * (m ^ 2 + a * m * e ^ 2 + b * e ^ 4)) :
    Int.gcd (m ^ 2 - b * e ^ 4) (2 * e * k) ∣ 4 * b.natAbs * (b.natAbs * (a ^ 2 - 4 * b).natAbs) := by
  set n : ℤ := m ^ 2 - b * e ^ 4 with hn
  set g : ℕ := Int.gcd n (2 * e * k) with hg
  have hgn : (g : ℤ) ∣ n := Int.gcd_dvd_left _ _
  have hgf : (g : ℤ) ∣ 2 * e * k := Int.gcd_dvd_right _ _
  have hne : IsCoprime n e := by
    have : n = m ^ 2 + e * (-b * e ^ 3) := by rw [hn]; ring
    rw [this]; exact hcop.pow_left.add_mul_left_left _
  have hge : IsCoprime (g : ℤ) e := hne.of_isCoprime_of_dvd_left hgn
  have hg2k : (g : ℤ) ∣ 2 * k := by
    have : (g : ℤ) ∣ 2 * k * e := by have e1 : 2 * k * e = 2 * e * k := by ring
                                     rw [e1]; exact hgf
    exact hge.dvd_of_dvd_mul_right this
  set w : ℤ := a * m + 2 * b * e ^ 2 with hw
  have hsq : (g : ℤ) ^ 2 ∣ 4 * (m * (m ^ 2 + a * m * e ^ 2 + b * e ^ 4)) := by
    have := pow_dvd_pow_of_dvd hg2k 2
    have e1 : (2 * k) ^ 2 = 4 * (m * (m ^ 2 + a * m * e ^ 2 + b * e ^ 4)) := by rw [← hk]; ring
    rwa [e1] at this
  have hg1 : (g : ℤ) ∣ 4 * (m * (m ^ 2 + a * m * e ^ 2 + b * e ^ 4)) := dvd_trans (dvd_pow_self _ (by norm_num)) hsq
  obtain ⟨q, hq⟩ := hgn
  have h4 : (g : ℤ) ∣ 4 * m * w * e ^ 2 := by
    have e1 : 4 * m * w * e ^ 2 = 4 * (m * (m ^ 2 + a * m * e ^ 2 + b * e ^ 4)) - (g : ℤ) * (4 * m * q) := by
      have : n = (g : ℤ) * q := hq
      rw [hw]; rw [hn] at this
      linear_combination (-4 * m) * this
    rw [e1]
    exact dvd_sub hg1 (dvd_mul_right _ _)
  have h5 : (g : ℤ) ∣ 4 * m * w := (hge.pow_right (n := 2)).dvd_of_dvd_mul_right h4
  -- gcd(g, m) | b
  have hu : ((Int.gcd (g : ℤ) m : ℕ) : ℤ) ∣ b := by
    set u : ℕ := Int.gcd (g : ℤ) m
    have hum : (u : ℤ) ∣ m := Int.gcd_dvd_right _ _
    have hug : (u : ℤ) ∣ (g : ℤ) := Int.gcd_dvd_left _ _
    have hun : (u : ℤ) ∣ n := dvd_trans hug ⟨q, hq⟩
    have hbe : (u : ℤ) ∣ b * e ^ 4 := by
      have : b * e ^ 4 = m ^ 2 - n := by rw [hn]; ring
      rw [this]; exact dvd_sub (dvd_pow hum (by norm_num)) hun
    have hue : IsCoprime (u : ℤ) e := hcop.of_isCoprime_of_dvd_left hum
    exact (hue.pow_right (n := 4)).dvd_of_dvd_mul_right hbe
  -- gcd(g, w) | b b'
  have hv : ((Int.gcd (g : ℤ) w : ℕ) : ℤ) ∣ b * (a ^ 2 - 4 * b) := by
    set v : ℕ := Int.gcd (g : ℤ) w
    have hvw : (v : ℤ) ∣ w := Int.gcd_dvd_right _ _
    have hvg : (v : ℤ) ∣ (g : ℤ) := Int.gcd_dvd_left _ _
    have hvn : (v : ℤ) ∣ n := dvd_trans hvg ⟨q, hq⟩
    have hbe : (v : ℤ) ∣ b * (a ^ 2 - 4 * b) * e ^ 4 := by
      have : b * (a ^ 2 - 4 * b) * e ^ 4 = w ^ 2 - 4 * b * e ^ 2 * w - a ^ 2 * n := by rw [hw, hn]; ring
      rw [this]
      exact dvd_sub (dvd_sub (dvd_pow hvw (by norm_num)) (dvd_mul_of_dvd_right hvw _)) (dvd_mul_of_dvd_right hvn _)
    have hve : IsCoprime (v : ℤ) e := hge.of_isCoprime_of_dvd_left hvg
    exact (hve.pow_right (n := 4)).dvd_of_dvd_mul_right hbe
  -- assemble in ℕ
  have hgN : g ∣ 4 * m.natAbs * w.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr h5
    simpa [Int.natAbs_mul, mul_assoc] using this
  have hgcd : g = Nat.gcd g (4 * m.natAbs * w.natAbs) := (Nat.gcd_eq_left hgN).symm
  have hu' : Int.gcd (g : ℤ) m ∣ b.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hu
    simpa using this
  have hv' : Int.gcd (g : ℤ) w ∣ b.natAbs * (a ^ 2 - 4 * b).natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hv
    simpa [Int.natAbs_mul] using this
  have hu2 : Int.gcd (g : ℤ) m = Nat.gcd g m.natAbs := by simp [Int.gcd]
  have hv2 : Int.gcd (g : ℤ) w = Nat.gcd g w.natAbs := by simp [Int.gcd]
  rw [hu2] at hu'; rw [hv2] at hv'
  have c1 : Nat.gcd g (4 * m.natAbs * w.natAbs) ∣ Nat.gcd g (4 * m.natAbs) * Nat.gcd g w.natAbs := _root_.gcd_mul_dvd_mul_gcd _ _ _
  have c2 : Nat.gcd g (4 * m.natAbs) ∣ Nat.gcd g 4 * Nat.gcd g m.natAbs := _root_.gcd_mul_dvd_mul_gcd _ _ _
  have c3 : Nat.gcd g 4 ∣ 4 := Nat.gcd_dvd_right _ _
  exact (dvd_of_eq hgcd).trans (c1.trans ((mul_dvd_mul_right c2 _).trans (mul_dvd_mul (mul_dvd_mul c3 hu') hv')))

end Erdos634.Draft.B633EA
