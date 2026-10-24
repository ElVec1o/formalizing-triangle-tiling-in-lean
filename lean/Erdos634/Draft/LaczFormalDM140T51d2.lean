-- Draft/LaczFormalDM140T51d2.lean -- Laczkovich (Discrete Math. 140 (1995)) Thm 5.1, A2 (the cases a/n in {1/3,1/4,1/6,1/10,3/10}, p >= 3):
--   from `ConjTile` (conjugate tilings at k = 3,5,7,9,11,13) and Lemma 5.2 to: p = 4 & q = 0 & n = 4a (E1: T isosceles right), or the
--   printed conclusion `NOutP` (cases (i)-(vi)), or p = 6, q = 0, n = 6a (the "case (4)" that is passed to A3/A4).
--   Printed reading: a/n = 1/3 is impossible here (p = 3, q = 0 is excluded by the front lemma), the printed 1/5 is excluded by Lemma 5.2.
--   The finite verification is one `decide` per family (e, M) = (1,4), (1,6), (1,10), (3,10), over the tiles forced by gcd(a,b,c) = 1
--   (s <= q, b <= M, p < M): `caseB`; the survivors of the conjugate test at k in {3,5,7,9,11,13} are exactly (n;a,b,c;p,q) =
--   (4;1,1,2;3,1), (6;1,1,4;3..5), (6;1,2,3;4,1), (6;1,3,2;3,1), (10;1,7,2;3,1), (10;3,1,6;3,1) and all of them satisfy `NOutP`.
-- NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 5.1), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDM140T51d1

namespace Erdos634.Draft.LaczFormal4
namespace T51d

/-- CRT lift: `k = r (mod m)` and `k` prime to `N` (the argument inside Lemma 5.2 of the print). -/
theorem lift_coprime (r m N : ℕ) (hr : Nat.Coprime r m) (hm : 0 < m) (hN : 0 < N) :
    ∃ k : ℕ, k % m = r % m ∧ Nat.Coprime k N := by
  set i := ∏ p ∈ N.primeFactors.filter (fun p => ¬ p ∣ r), p with hi
  refine ⟨r + i * m, by simp [Nat.add_mul_mod_self_right], ?_⟩
  apply Nat.coprime_of_dvd
  intro p hp hpk hpN
  by_cases hpr : p ∣ r
  · have hin : p ∣ i * m := (Nat.dvd_add_right hpr).mp hpk
    have hpn1 : ¬ p ∣ m := fun hh =>
      hp.one_lt.ne' (Nat.eq_one_of_dvd_one (hr ▸ Nat.dvd_gcd hpr hh))
    have hpi : ¬ p ∣ i := by
      intro hpi
      obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hpi
      have hqm := Finset.mem_filter.mp hq
      have : p = q := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hqm.1)).mp hpq
      exact hqm.2 (this ▸ hpr)
    rcases (Nat.Prime.dvd_mul hp).mp hin with h' | h'
    · exact hpi h'
    · exact hpn1 h'
  · have hpmem : p ∈ N.primeFactors.filter (fun p => ¬ p ∣ r) :=
      Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpN, by omega⟩, hpr⟩
    have hpi : p ∣ i := Finset.dvd_prod_of_mem _ hpmem
    have : p ∣ r := (Nat.dvd_add_left (dvd_mul_of_dvd_left hpi m)).mp hpk
    exact hpr this

def convB (n a b c p q k : ℕ) : Bool :=
  !(Nat.gcd k (2 * n) == 1) ||
  [true, false].any fun η => decide (0 < cj n k a η ∧ 0 < cj n k b η ∧ 0 < cj n k c η ∧
    cj n k a η + cj n k b η + cj n k c η = n ∧ p * cj n k a η + q * cj n k b η = n)

theorem convB_of {n a b c p q : ℕ} {V : ℕ × ℕ × ℕ → Prop} (h : ConjTile n a b c p q V) (k : ℕ) :
    convB n a b c p q k = true := by
  unfold convB
  by_cases hk : Nat.gcd k (2 * n) = 1
  · obtain ⟨η, h1, h2, h3, h4, h5, -⟩ := h k hk
    simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
    right
    exact ⟨η, by cases η <;> simp, h1, h2, h3, h4, h5⟩
  · simp [hk]

def survB2 (n a b c p q : ℕ) : Bool := [3, 5, 7, 9, 11, 13].all (convB n a b c p q)

def finB (n a b c p q : ℕ) : Bool := !(survB2 n a b c p q) || tgtB n a b c p q

theorem finB_sound {n a b c p q : ℕ} {V : ℕ × ℕ × ℕ → Prop} (hconj : ConjTile n a b c p q V)
    (h : finB n a b c p q = true) : tgtB n a b c p q = true := by
  have hs : survB2 n a b c p q = true := by
    simp only [survB2, List.all_eq_true]
    intro k _; exact convB_of hconj k
  simpa [finB, hs] using h

def caseB (e M : ℕ) : Bool :=
  (List.range 10).all fun s => (List.range 11).all fun b => (List.range 10).all fun p => (List.range 10).all fun q =>
    !decide (0 < s ∧ 0 < b ∧ 3 ≤ p ∧ 0 < q ∧ q ≤ p ∧ Nat.gcd s b = 1 ∧ p * (e * s) + q * b = M * s ∧ e * s + b < M * s) ||
    finB (M * s) (e * s) b (M * s - e * s - b) p q

theorem caseB_4 : caseB 1 4 = true := by decide +kernel
theorem caseB_6 : caseB 1 6 = true := by decide +kernel
theorem caseB_10 : caseB 1 10 = true := by decide +kernel
theorem caseB_3_10 : caseB 3 10 = true := by decide +kernel

theorem caseB_sound {e M : ℕ} (h : caseB e M = true) {s b p q : ℕ} (hs : s < 10) (hb : b < 11) (hp : p < 10)
    (hq : q < 10) (g1 : 0 < s) (g2 : 0 < b) (g3 : 3 ≤ p) (g4 : 0 < q) (g5 : q ≤ p) (g6 : Nat.gcd s b = 1)
    (g7 : p * (e * s) + q * b = M * s) (g8 : e * s + b < M * s) :
    finB (M * s) (e * s) b (M * s - e * s - b) p q = true := by
  simp only [caseB, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  rcases h s hs b hb p hp q hq with hh | hh
  · exact absurd ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ hh
  · exact hh

theorem cop_s {a b c n e M s : ℕ} (hsum : a + b + c = n) (ha : a = e * s) (hn : n = M * s)
    (hg : Nat.gcd a (Nat.gcd b c) = 1) : Nat.gcd s b = 1 := by
  have hgs : Nat.gcd s b ∣ s := Nat.gcd_dvd_left s b
  have hgb : Nat.gcd s b ∣ b := Nat.gcd_dvd_right s b
  have hga : Nat.gcd s b ∣ a := ha ▸ Dvd.dvd.mul_left hgs e
  have hgn : Nat.gcd s b ∣ n := hn ▸ Dvd.dvd.mul_left hgs M
  have hgc : Nat.gcd s b ∣ c := by
    have : Nat.gcd s b ∣ a + b + c := hsum ▸ hgn
    exact (Nat.dvd_add_right (dvd_add hga hgb)).mp this
  have : Nat.gcd s b ∣ 1 := hg ▸ Nat.dvd_gcd hga (Nat.dvd_gcd hgb hgc)
  exact Nat.eq_one_of_dvd_one this

theorem bounds_fam {e M s b p q : ℕ} (hs0 : 0 < s) (hb0 : 0 < b) (hq0 : 0 < q) (hcop : Nat.gcd s b = 1)
    (hpq : p * (e * s) + q * b = M * s) : s ≤ q ∧ b ≤ M ∧ p * e < M := by
  have hqb : 0 < q * b := Nat.mul_pos hq0 hb0
  have hlt : p * e < M := by
    have : (p * e) * s < M * s := by nlinarith
    exact Nat.lt_of_mul_lt_mul_right this
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_lt hlt
  have hqbt : q * b = (t + 1) * s := by
    have : p * (e * s) + q * b = (p * e + t + 1) * s := by rw [← ht]; exact hpq
    nlinarith
  have h1 : s ∣ q := by
    have : s ∣ q * b := ⟨t + 1, by rw [hqbt]; ring⟩
    exact (Nat.Coprime.dvd_of_dvd_mul_right (k := s) (n := b) (m := q) hcop this)
  have h2 : b ∣ t + 1 := by
    have : b ∣ (t + 1) * s := ⟨q, by rw [← hqbt]; ring⟩
    exact (Nat.Coprime.dvd_of_dvd_mul_right (k := b) (n := s) (m := t + 1) (by rw [Nat.Coprime, Nat.gcd_comm]; exact hcop) this)
  refine ⟨Nat.le_of_dvd hq0 h1, ?_, hlt⟩
  have := Nat.le_of_dvd (by omega) h2
  omega

theorem fam_gen {e M s n a b c p q : ℕ} {V : ℕ × ℕ × ℕ → Prop} (hcB : caseB e M = true) (hM : M ≤ 10) (he : 1 ≤ e)
    (ha_ : a = e * s) (hn_ : n = M * s) (hs0 : 0 < s) (hb0 : 0 < b) (hc0 : 0 < c) (hsum : a + b + c = n)
    (hg : Nat.gcd a (Nat.gcd b c) = 1) (hp3 : 3 ≤ p) (hq0 : 0 < q) (hqp : q ≤ p) (hpq : p * a + q * b = n)
    (hconj : ConjTile n a b c p q V) (u0 u1 u2 w0 w1 w2 : ℕ) (hu : u0 + u1 + u2 = p) (hw : w0 + w1 + w2 = q)
    (h0 : 0 < u0 + w0) (h1 : 0 < u1 + w1) (h2 : 0 < u2 + w2) :
    NOutP (n : ℤ) a b c (tg a b u0 u1 u2 w0 w1 w2) := by
  have hcop := cop_s hsum ha_ hn_ hg
  subst ha_ hn_
  obtain ⟨hsq, hbM, hpe⟩ := bounds_fam hs0 hb0 hq0 hcop hpq
  have hpM : p < M := lt_of_le_of_lt (Nat.le_mul_of_pos_right p he) hpe
  have hcc : c = M * s - e * s - b := by omega
  have key := caseB_sound hcB (s := s) (b := b) (p := p) (q := q) (by omega) (by omega) (by omega) (by omega) hs0 hb0 hp3 hq0 hqp hcop hpq
    (by omega)
  have := tgtB_sound (finB_sound (hcc ▸ hconj) key) u0 u1 u2 w0 w1 w2 hu hw h0 h1 h2
  rw [hcc]; exact this

theorem a2_values {n a b p q : ℕ} {c : ℕ} {V : ℕ × ℕ × ℕ → Prop} (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (hsum : a + b + c = n) (hp : 3 ≤ p) (hpq : p * a + q * b = n) (hconj : ConjTile n a b c p q V) :
    n = 3 * a ∨ n = 4 * a ∨ n = 6 * a ∨ n = 10 * a ∨ 10 * a = 3 * n := by
  have h3a : 3 * a ≤ n := by have := Nat.mul_le_mul_right a hp; omega
  exact Erdos634.Draft.LaczFormal.lacz_lemma_5_2_values ha (by omega) h3a (far_a hn hp hconj)

end T51d
end Erdos634.Draft.LaczFormal4

#print axioms Erdos634.Draft.LaczFormal4.T51d.fam_gen
#print axioms Erdos634.Draft.LaczFormal4.T51d.caseB_3_10
