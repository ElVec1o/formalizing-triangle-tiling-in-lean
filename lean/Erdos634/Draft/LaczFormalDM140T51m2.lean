import Mathlib
import Erdos634.Draft.LaczFormalDM140T51k1
import Erdos634.Draft.LaczFormalDM140T51m1
-- Draft/LaczFormalDM140T51m2.lean -- Laczkovich (Discrete Math. 140 (1995)) Thm 5.1 (iii), corner count (3,0), FOR ALL n:
--   `thm51_case_iii_exact`: 3 | n, 0 < b, 3b < 2n, `T51k.adm n b` (conjugate condition for every k prime to 2n)  ==>  b/n is one of
--   1/30, 1/12, 1/6, 7/30, 1/3, 13/30, 1/2, 7/12, 19/30.   No bound on n.
--   Route: reduce b/n to lowest terms s/m (N = m if 3 | m, N = 3m otherwise), lift units mod 2N to units mod 2n (ZMod.unitsMap_surjective),
--   pick witnesses k by inverses/CRT; 3 | m forces m < 42 (T51m.exists_unit_two_mod_three, elementary; replaces Breusch), 3 not| m forces m < 3;
--   then T51k.adm_survivors (n <= 126, kernel decide) finishes.
-- NOTE, UNAUDITED.  Standard axioms, no sorry.  Credit: Laczkovich (DM 140 (1995) Thm 5.1, Lemma 5.2), Beeson-Zhang.
namespace Erdos634.Draft.LaczFormal4
namespace T51m

def admP (n b : Nat) : Prop :=
  ∀ k, k < 2 * n → Nat.gcd k (2 * n) = 1 →
    (k % 3 = 1 → 0 < (k * b) % n ∧ 3 * ((k * b) % n) < 2 * n) ∧ (k % 3 = 2 → n < 3 * ((k * b) % n))

theorem adm_iff {n b : Nat} : T51k.adm n b = true ↔ admP n b := by
  unfold T51k.adm admP
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq,
    beq_iff_eq]
  constructor
  · intro h k hk hg
    have := h k hk
    rcases this with h1 | h1
    · exact absurd hg h1
    · constructor
      · intro h3
        rw [if_pos (by simpa using h3)] at h1
        simpa using h1
      · intro h3
        rw [if_neg (by omega), if_pos (by simpa using h3)] at h1
        simpa using h1
  · intro h k hk
    by_cases hg : Nat.gcd k (2 * n) = 1
    · right
      obtain ⟨h1, h2⟩ := h k hk hg
      by_cases h3 : k % 3 = 1
      · simp [h3, h1 h3]
      · by_cases h4 : k % 3 = 2
        · simp [h3, h4, h2 h4]
        · simp [h3, h4]
    · left; exact hg

theorem lift_exists {d M a : Nat} (hM : 0 < M) (hdM : d ∣ M) (ha : Nat.Coprime a d) :
    ∃ k, k < M ∧ Nat.Coprime k M ∧ k ≡ a [MOD d] := by
  haveI : NeZero M := ⟨by omega⟩
  obtain ⟨v, hv⟩ := ZMod.unitsMap_surjective hdM (ZMod.unitOfCoprime a ha)
  refine ⟨(v : ZMod M).val, ZMod.val_lt _, ZMod.val_coe_unit_coprime v, ?_⟩
  have h1 := congrArg (fun x : (ZMod d)ˣ => (x : ZMod d)) hv
  simp only [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime] at h1
  have h2 : (((v : ZMod M).val : Nat) : ZMod d) = (a : ZMod d) := by
    rw [← h1, ZMod.cast_eq_val]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).1 h2

theorem wit {N B r : Nat} (hN : 1 < N) (hcB : Nat.Coprime B N) (hr : Nat.Coprime r N) :
    ∃ k, k < 2 * N ∧ Nat.Coprime k (2 * N) ∧ (k * B) % N = r % N := by
  obtain ⟨a, _, ha⟩ := Nat.exists_mul_mod_eq_of_coprime r hcB (by omega)
  have hmod : B * a ≡ r [MOD N] := ha
  have hcop : Nat.Coprime (B * a) N := by
    unfold Nat.Coprime; rw [hmod.gcd_eq]; exact hr
  have haN : Nat.Coprime a N := (Nat.coprime_mul_iff_left.1 hcop).2
  obtain ⟨k, hk, hkc, hkm⟩ := lift_exists (by omega : 0 < 2 * N) (Dvd.intro_left 2 rfl) haN
  refine ⟨k, hk, hkc, ?_⟩
  have : k * B ≡ a * B [MOD N] := hkm.mul_right B
  have h2 : a * B ≡ r [MOD N] := by rw [mul_comm]; exact hmod
  exact this.trans h2

theorem red {n b N B h : Nat} (hN : 0 < N) (hh : 0 < h) (hN3 : 3 ∣ N) (hn : n = N * h) (hb : b = B * h)
    (H : admP n b) : admP N B := by
  intro k' hk' hg
  have hcop : Nat.Coprime k' (2 * N) := hg
  have hdvd : 2 * N ∣ 2 * n := ⟨h, by rw [hn]; ring⟩
  obtain ⟨k, hk, hkc, hkm⟩ := lift_exists (by rw [hn]; positivity : 0 < 2 * n) hdvd hcop
  have hk3 : k % 3 = k' % 3 := hkm.of_dvd (Dvd.dvd.mul_left hN3 2)
  have hkN : k ≡ k' [MOD N] := hkm.of_dvd (Dvd.intro_left 2 rfl)
  have hmodN : (k * B) % N = (k' * B) % N := hkN.mul_right B
  have hfn : (k * b) % n = ((k * B) % N) * h := by
    have e : k * b = (k * B) * h := by rw [hb]; ring
    rw [e, hn, Nat.mul_mod_mul_right]
  obtain ⟨H1, H2⟩ := H k hk hkc
  rw [hfn] at H1 H2
  subst hn
  rw [← hmodN, ← hk3]
  set f := (k * B) % N with hf
  constructor
  · intro h3
    obtain ⟨a1, a2⟩ := H1 h3
    refine ⟨Nat.pos_of_ne_zero (by rintro h0; rw [h0] at a1; simp at a1), ?_⟩
    have e1 : 3 * (f * h) = (3 * f) * h := by ring
    have e2 : 2 * (N * h) = (2 * N) * h := by ring
    rw [e1, e2] at a2
    exact Nat.lt_of_mul_lt_mul_right a2
  · intro h3
    have a := H2 h3
    have e1 : 3 * (f * h) = (3 * f) * h := by ring
    rw [e1] at a
    exact Nat.lt_of_mul_lt_mul_right a

theorem caseI {N B : Nat} (hN3 : 3 ∣ N) (hN0 : 0 < N) (hcop : Nat.Coprime B N) (H : admP N B) : N < 42 := by
  by_contra hN
  push Not at hN
  have hB3 : B % 3 = 1 ∨ B % 3 = 2 := by
    have : ¬ 3 ∣ B := fun hd => by
      have := Nat.dvd_gcd hd hN3
      rw [hcop] at this; omega
    omega
  rcases hB3 with hB | hB
  · obtain ⟨u, hu3, hu2, huc⟩ := exists_unit_two_mod_three hN3 hN
    obtain ⟨k, hk, hkc, hkB⟩ := wit (by omega : 1 < N) hcop huc
    have hu : u % N = u := Nat.mod_eq_of_lt (by omega)
    rw [hu] at hkB
    have e : (k * B) % 3 = u % 3 := by
      have := (Nat.ModEq.of_dvd hN3 (show k * B ≡ u [MOD N] by rw [Nat.ModEq, hkB, hu]))
      exact this
    rw [Nat.mul_mod, hB] at e
    have hk3 : k % 3 = 2 := by omega
    have := (H k hk hkc).2 hk3
    rw [hkB] at this
    omega
  · have c1 : Nat.Coprime 1 N := Nat.coprime_one_left N
    obtain ⟨k, hk, hkc, hkB⟩ := wit (by omega : 1 < N) hcop c1
    have hu : 1 % N = 1 := Nat.mod_eq_of_lt (by omega)
    rw [hu] at hkB
    have e : (k * B) % 3 = 1 := by
      have := (Nat.ModEq.of_dvd hN3 (show k * B ≡ 1 [MOD N] by rw [Nat.ModEq, hkB, hu]))
      exact this
    rw [Nat.mul_mod, hB] at e
    have hk3 : k % 3 = 2 := by omega
    have := (H k hk hkc).2 hk3
    rw [hkB] at this
    omega

theorem caseII {m s : Nat} (hm3 : ¬ 3 ∣ m) (hm0 : 0 < m) (hcop : Nat.Coprime s m)
    (H : admP (3 * m) (3 * s)) : m < 3 := by
  by_contra hm
  push Not at hm
  obtain ⟨s', _, hs'⟩ := Nat.exists_mul_mod_eq_of_coprime 1 hcop (by omega)
  have h1m : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
  rw [h1m] at hs'
  have hs'c : Nat.Coprime s' m := by
    have : Nat.Coprime (s * s') m := by
      unfold Nat.Coprime
      rw [show Nat.gcd (s * s') m = Nat.gcd 1 m from (show s * s' ≡ 1 [MOD m] by rw [Nat.ModEq, hs', Nat.mod_eq_of_lt (by omega)]).gcd_eq]
      simp
    exact (Nat.coprime_mul_iff_left.1 this).2
  have c3m : Nat.Coprime 3 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hm3
  obtain ⟨a, ha3, ham⟩ := Nat.chineseRemainder c3m 2 s'
  have ha3' : a % 3 = 2 := ha3
  have ha3c : Nat.Coprime a 3 := by
    apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    omega
  have hamc : Nat.Coprime a m := by
    unfold Nat.Coprime; rw [ham.gcd_eq]; exact hs'c
  obtain ⟨k, hk, hkc, hkm⟩ := lift_exists (by omega : 0 < 2 * (3 * m)) (Dvd.intro_left 2 rfl)
    (Nat.Coprime.mul_right ha3c hamc)
  have hk3 : k % 3 = 2 := by
    have := hkm.of_dvd (Dvd.intro m rfl : 3 ∣ 3 * m)
    have h2 : k % 3 = a % 3 := this
    omega
  have hkm' : k ≡ s' [MOD m] := (hkm.of_dvd (Dvd.intro_left 3 rfl : m ∣ 3 * m)).trans ham
  have hks : (k * s) % m = 1 := by
    have : k * s ≡ s' * s [MOD m] := hkm'.mul_right s
    have h2 : (k * s) % m = (s' * s) % m := this
    rw [h2, mul_comm s' s, hs']
  have e : (k * (3 * s)) % (3 * m) = 3 * ((k * s) % m) := by
    have : k * (3 * s) = 3 * (k * s) := by ring
    rw [this, Nat.mul_mod_mul_left]
  have := (H k hk hkc).2 hk3
  rw [e, hks] at this
  omega

theorem known_scale {n b N B h : Nat} (hn : n = N * h) (hb : b = B * h)
    (H : T51k.known N B = true) : T51k.known n b = true := by
  simp only [T51k.known, List.any_eq_true, beq_iff_eq] at H ⊢
  obtain ⟨p, hp, e⟩ := H
  refine ⟨p, hp, ?_⟩
  rw [hb, hn, mul_right_comm, e]; ring

theorem thm51_case_iii_exact {n b : Nat} (hn3 : 3 ∣ n) (hn0 : 0 < n) (hb0 : 0 < b) (hb : 3 * b < 2 * n)
    (h : T51k.adm n b = true) : T51k.known n b = true := by
  have H := adm_iff.1 h
  set g := Nat.gcd b n with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right _ hn0
  obtain ⟨s, hs⟩ : g ∣ b := Nat.gcd_dvd_left b n
  obtain ⟨m, hm⟩ : g ∣ n := Nat.gcd_dvd_right b n
  have hcop : Nat.Coprime s m := by
    have := Nat.coprime_div_gcd_div_gcd (m := b) (n := n) hgpos
    rw [← hg] at this
    have e1 : b / g = s := by rw [hs]; exact Nat.mul_div_cancel_left s hgpos
    have e2 : n / g = m := by rw [hm]; exact Nat.mul_div_cancel_left m hgpos
    rwa [e1, e2] at this
  have hm0 : 0 < m := by rcases Nat.eq_zero_or_pos m with h0 | h0 <;> [(subst h0; simp at hm; omega); exact h0]
  have hs0 : 0 < s := by rcases Nat.eq_zero_or_pos s with h0 | h0 <;> [(subst h0; simp at hs; omega); exact h0]
  have hmg : n = m * g := by rw [hm]; ring
  have hsg : b = s * g := by rw [hs]; ring
  have h3sm : 3 * s < 2 * m := by
    have : 3 * s * g < 2 * m * g := by nlinarith
    exact Nat.lt_of_mul_lt_mul_right this
  by_cases h3m : 3 ∣ m
  · have Hr : admP m s := red (h := g) (by omega) hgpos h3m hmg hsg H
    have hm42 := caseI h3m hm0 hcop Hr
    have hadm : T51k.adm m s = true := adm_iff.2 Hr
    exact known_scale hmg hsg (T51k.adm_survivors h3m hm0 (by omega) hs0 h3sm hadm)
  · have h3g : 3 ∣ g := by
      have : 3 ∣ m * g := hmg ▸ hn3
      rcases (Nat.Prime.dvd_mul Nat.prime_three).1 this with h | h
      · exact absurd h h3m
      · exact h
    obtain ⟨g', hg'⟩ := h3g
    have hg'0 : 0 < g' := by omega
    have hmg' : n = (3 * m) * g' := by rw [hmg, hg']; ring
    have hsg' : b = (3 * s) * g' := by rw [hsg, hg']; ring
    have Hr : admP (3 * m) (3 * s) := red (h := g') (by omega) hg'0 (Dvd.intro m rfl) hmg' hsg' H
    have hm3 := caseII h3m hm0 hcop Hr
    have hadm : T51k.adm (3 * m) (3 * s) = true := adm_iff.2 Hr
    exact known_scale hmg' hsg' (T51k.adm_survivors (Dvd.intro m rfl) (by omega) (by omega) (by omega)
      (by omega) hadm)

end T51m
end Erdos634.Draft.LaczFormal4
