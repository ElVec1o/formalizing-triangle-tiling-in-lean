import Erdos634.Draft.BeesonIsoArith

/-!
# Beeson map, batch 21a: I-L11.8 (arithmetic/counting core), R-L31 (angle and pigeon-hole cores)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974 v7, Lemma 11.8), Beeson-Roșu (arXiv 2607.23453 v2, Lemma 31),
Zhang, Laczkovich, Paliy, Herdt.  Formalization debt, not progress on the /goal outcomes.

* `l11_8_arith`: the whole length-counting heart of printed Lemma 11.8.  Primitive integer tile `(a,b,c)`,
  `c^2 = a^2 + ab`, triangle inequalities.  A tile edge `EF` of length `L in {a,b,c}` (Tile 1, south) cannot be the sum of the
  edges of `n >= 2` tiles on the north (`x` a-edges, `y` b-edges, `z` c-edges, `x a + y b + z c = L`, `x+y+z >= 2`).  This covers
  the printed case analysis (and the printed "Similarly" for the b edge, which the printed text only argues for a-edges and
  b-edges on the north; here every mixture is excluded).  NOT included: the geometric part (angle at `E`, `F` equals `alpha`, two
  tiles on the north, `EF` a single tile edge on the south), which needs the dissection framework.
* `l31_vertex`: first paragraph of printed Lemma 31 (Beeson-Roșu): at a boundary vertex `pα+qβ+rγ = π`, `γ>π/2` and `α/β`
  irrational, `r >= 1` forces `p = q = r = 1`.
* `l31_pigeonhole`: the "every side has a c edge" argument: `n` tiles along a segment, each with a γ angle at one endpoint of
  its own edge, at most one γ per point, none at the two ends of the segment: impossible.

-/

namespace Erdos634.BeesonMap21a

theorem cop_ab (a b c : ℕ) (hc : c ^ 2 = a ^ 2 + a * b) (h : Nat.gcd (Nat.gcd a b) c = 1) : Nat.Coprime a b := by
  have hga : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
  have hgb : Nat.gcd a b ∣ b := Nat.gcd_dvd_right a b
  have h2 : Nat.gcd a b ^ 2 ∣ c ^ 2 := by
    rw [hc]
    exact dvd_add (pow_dvd_pow_of_dvd hga 2) (by rw [pow_two]; exact mul_dvd_mul hga hgb)
  have hgc : Nat.gcd a b ∣ c := (Nat.pow_dvd_pow_iff two_ne_zero).mp h2
  have : Nat.gcd a b ∣ 1 := by rw [← h]; exact Nat.dvd_gcd dvd_rfl hgc
  exact Nat.dvd_one.mp this

theorem no_sq_plus (a y : ℕ) (ha : 0 < a) (h : y ^ 2 = a ^ 2 + a) : False := by
  rcases Nat.lt_or_ge a y with h1 | h1
  · nlinarith
  · nlinarith

/-- **Lemma 11.8 (Beeson), arithmetic/counting core.** -/
theorem l11_8_arith (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : c ^ 2 = a ^ 2 + a * b)
    (hg : Nat.gcd (Nat.gcd a b) c = 1) (h1 : c < a + b) (h2 : b < a + c) (x y z L : ℕ) (hn : 2 ≤ x + y + z)
    (hL : L = a ∨ L = b ∨ L = c) (hE : x * a + y * b + z * c = L) : False := by
  have hcop := cop_ab a b c hc hg
  have hac : a < c := by
    by_contra hh
    push_neg at hh
    nlinarith [Nat.mul_pos ha hb]
  have hcpos : 0 < c := by omega
  have hxa : ∀ n : ℕ, 1 ≤ n → a ≤ n * a := fun n hn => Nat.le_mul_of_pos_left a hn
  have hyb : ∀ n : ℕ, 1 ≤ n → b ≤ n * b := fun n hn => Nat.le_mul_of_pos_left b hn
  have hzc : ∀ n : ℕ, 1 ≤ n → c ≤ n * c := fun n hn => Nat.le_mul_of_pos_left c hn
  rcases hL with hL | hL | hL
  · -- L = a
    rw [hL] at hE
    have hz : z = 0 := by
      by_contra hz
      have := hzc z (Nat.pos_of_ne_zero hz)
      omega
    subst hz
    have hx : x = 0 := by
      by_contra hx
      have h3 := hxa x (Nat.pos_of_ne_zero hx)
      have hy : y * b = 0 := by omega
      have hy0 : y = 0 := by
        rcases Nat.mul_eq_zero.mp hy with h | h
        · exact h
        · omega
      subst hy0
      have : x = 1 := by nlinarith
      omega
    subst hx
    have hbd : b ∣ a := ⟨y, by linarith⟩
    have hb1 : b = 1 := Nat.Coprime.eq_one_of_dvd hcop.symm hbd
    subst hb1
    have hya : a = y := by linarith
    subst hya
    exact no_sq_plus a c ha (by nlinarith)
  · -- L = b
    rw [hL] at hE
    have hy : y = 0 := by
      by_contra hy
      have h3 := hyb y (Nat.pos_of_ne_zero hy)
      by_cases hy2 : 2 ≤ y
      · have : 2 * b ≤ y * b := Nat.mul_le_mul_right b hy2
        omega
      · have hy1 : y = 1 := by omega
        subst hy1
        have hx0 : x = 0 := by
          rcases Nat.mul_eq_zero.mp (show x * a = 0 by omega) with h | h
          · exact h
          · omega
        have hz0 : z = 0 := by
          rcases Nat.mul_eq_zero.mp (show z * c = 0 by omega) with h | h
          · exact h
          · omega
        omega
    subst hy
    have hb' : 0 < b := hb
    obtain ⟨k, m, hkm, hk1, hk2, hak, hbm, hckm⟩ :=
      Erdos634.Draft.BeesonIsoArith.l11_2_fwd a b c hb hc hg h2
    have hkd : k ∣ m ^ 2 := by
      have h5 : k ∣ b + k ^ 2 := by
        have : k ∣ b := by
          have e : b = x * a + z * c := by omega
          rw [e, hak, hckm]
          exact dvd_add (Dvd.dvd.mul_left (dvd_pow_self k two_ne_zero) x)
            (Dvd.dvd.mul_left (dvd_mul_right k m) z)
        exact dvd_add this (dvd_pow_self k two_ne_zero)
      rwa [hbm] at h5
    have : k = 1 := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_right 2 hkm) hkd
    omega
  · -- L = c
    rw [hL] at hE
    have hz : z = 0 := by
      by_contra hz
      have h3 := hzc z (Nat.pos_of_ne_zero hz)
      have hz2 : z = 1 ∨ 2 ≤ z := by omega
      rcases hz2 with rfl | hz2
      · have hx0 : x * a = 0 := by omega
        have hy0 : y * b = 0 := by omega
        have hx : x = 0 := by
          rcases Nat.mul_eq_zero.mp hx0 with h | h
          · exact h
          · omega
        have hy : y = 0 := by
          rcases Nat.mul_eq_zero.mp hy0 with h | h
          · exact h
          · omega
        omega
      · nlinarith
    subst hz
    simp only [zero_mul, add_zero] at hE
    by_cases hx : x = 0
    · subst hx
      simp only [zero_mul, zero_add] at hE
      -- y * b = c
      have hbd : b ∣ a ^ 2 := by
        have h5 : b ∣ a ^ 2 + a * b := by
          rw [← hc, ← hE]
          exact ⟨y ^ 2 * b, by ring⟩
        exact (Nat.dvd_add_left (dvd_mul_left b a)).mp h5
      have hb1 : b = 1 := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_right 2 hcop.symm) hbd
      subst hb1
      have hyc : y = c := by simpa using hE
      subst hyc
      exact no_sq_plus a y ha (by simpa using hc)
    · by_cases hy : y = 0
      · subst hy
        simp only [zero_mul, add_zero] at hE
        -- x * a = c, x >= 2
        have hx2 : 2 ≤ x := by omega
        have e : a * (x ^ 2 * a) = a * (a + b) := by
          have : c ^ 2 = (x * a) ^ 2 := by rw [hE]
          nlinarith [hc, this]
        have e2 : x ^ 2 * a = a + b := Nat.eq_of_mul_eq_mul_left ha e
        have had : a ∣ b := by
          have : a ∣ a + b := ⟨x ^ 2, by linarith⟩
          exact (Nat.dvd_add_right (dvd_refl a)).mp this
        have hac' : a ∣ c := ⟨x, by rw [← hE]; ring⟩
        have : a ∣ 1 := by rw [← hg]; exact Nat.dvd_gcd (Nat.dvd_gcd dvd_rfl had) hac'
        have ha1 : a = 1 := Nat.dvd_one.mp this
        subst ha1
        have hcx : c = x := by omega
        subst hcx
        nlinarith
      · -- x, y >= 1: a + b <= c
        have := hxa x (Nat.pos_of_ne_zero hx)
        have := hyb y (Nat.pos_of_ne_zero hy)
        omega

/-- Non-vacuity of `l11_8_arith`: `(a,b,c) = (4,5,6)` (`gamma = 2 alpha`) satisfies every hypothesis, and each mixture
`x a + y b + z c = L` with `x+y+z >= 2` and `L in {4,5,6}` indeed fails. -/
theorem l11_8_arith_hyps_456 :
    (0 < 4 ∧ 0 < 5 ∧ 6 ^ 2 = 4 ^ 2 + 4 * 5 ∧ Nat.gcd (Nat.gcd 4 5) 6 = 1 ∧ 6 < 4 + 5 ∧ 5 < 4 + 6) := by
  decide

/-- Printed Lemma 31, first paragraph.  Angles at a boundary vertex: `p alpha + q beta + r gamma = pi`, `r >= 1`,
`gamma = pi - alpha - beta > pi/2`, `alpha/beta` irrational (no rationals `u/v` with `u beta = v alpha`).  Then
`p = q = r = 1`. -/
theorem l31_vertex {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : Real.pi / 2 < Real.pi - α - β)
    (hirr : ¬ ∃ q : ℚ, α = (q : ℝ) * β) (p q r : ℕ) (hr : 1 ≤ r)
    (h : (p : ℝ) * α + q * β + r * (Real.pi - α - β) = Real.pi) : p = 1 ∧ q = 1 ∧ r = 1 := by
  have hpi := Real.pi_pos
  have hr1 : r = 1 := by
    by_contra hne
    have : 2 ≤ r := by omega
    have h2 : (2 : ℝ) ≤ r := by exact_mod_cast this
    nlinarith
  subst hr1
  push_cast at h
  have key : ((p : ℝ) - 1) * α + ((q : ℝ) - 1) * β = 0 := by linarith
  by_cases hq : (q : ℝ) = 1
  · rw [hq] at key
    have : ((p : ℝ) - 1) * α = 0 := by linarith
    have hp : (p : ℝ) = 1 := by
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact absurd h hα.ne'
    exact ⟨by exact_mod_cast hp, by exact_mod_cast hq, rfl⟩
  · exfalso
    apply hirr
    refine ⟨-((q : ℚ) - 1) / ((p : ℚ) - 1), ?_⟩
    have hp1 : (p : ℝ) - 1 ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_add] at key
      rcases mul_eq_zero.mp key with h | h
      · exact hq (by linarith)
      · exact hβ.ne' h
    push_cast
    rw [div_mul_eq_mul_div, eq_div_iff (by exact_mod_cast hp1)]
    · nlinarith
 
/-- Pigeon-hole argument of printed Lemma 31 ("each side has a c edge"): `n` tiles on a side, tile `i` has its edge between
points `i` and `i+1` (points `0..n`), a γ angle `g i` at one of its two end points, no two γ at the same point
(`γ + γ > π`), none at the end points `0`, `n` of the side.  Impossible for `n >= 1`. -/
theorem l31_pigeonhole (n : ℕ) (hn : 1 ≤ n) (g : Fin n → ℕ) (hg : ∀ i, g i = i.val ∨ g i = i.val + 1)
    (hinj : Function.Injective g) (h0 : ∀ i, g i ≠ 0) (hn' : ∀ i, g i ≠ n) : False := by
  have hmap : ∀ i, g i ∈ Finset.Icc 1 (n - 1) := by
    intro i
    have := hg i
    have := h0 i
    have := hn' i
    have := i.isLt
    simp only [Finset.mem_Icc]
    omega
  have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin n))) g (fun i _ => hmap i) (fun i _ j _ h => hinj h)
  simp at this
  omega

end Erdos634.BeesonMap21a

#print axioms Erdos634.BeesonMap21a.l11_8_arith
#print axioms Erdos634.BeesonMap21a.l31_vertex
#print axioms Erdos634.BeesonMap21a.l31_pigeonhole
