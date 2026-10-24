-- Draft/LaczFormalDM140T51i6.lean -- Laczkovich (Discrete Math. 140 (1995)) Thm 5.1: the PRINTED output for rational angles (integer level), part 1.
--   `NPrint n a b c t`: the printed cases (i)-(vi) of Thm 5.1 in units pi/n (tile `(a,b,c)`, target `t`): (i) tile, (ii) gamma = pi/2 and (alpha,alpha,2 beta),
--   (iii) the four printed triples and T equilateral, (iv) (pi/6,pi/6,2pi/3) and (pi/6,pi/3,pi/2), (v) (pi/10,3pi/10,6pi/10) and (3pi/10,3pi/10,4pi/10),
--   (vi) (pi/10,2pi/10,7pi/10) and (pi/10,pi/10,8pi/10); case (vii) is the separate E1 branch.  `NPrintP`: for some ordering of the tile angles.
--   `fam_genP`: `T51d.fam_gen` with the conclusion `NPrintP` instead of the weaker `NOutP` (the finite families `caseP`, one kernel `decide` each).
-- NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 5.1), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDM140T51d9

namespace Erdos634.Draft.LaczFormal4
namespace T51dP
open T51d

def NPrint (n a b c : ℤ) (t : Fin 3 → ℤ) : Prop :=
  T3z t a b c ∨
  (2 * c = n ∧ T3z t a a (2 * b)) ∨
  (((6 * a = n ∧ 6 * b = n ∧ 3 * c = 2 * n) ∨ (3 * a = n ∧ 12 * b = n ∧ 12 * c = 7 * n) ∨
    (3 * a = n ∧ 30 * b = n ∧ 30 * c = 19 * n) ∨ (3 * a = n ∧ 30 * b = 7 * n ∧ 30 * c = 13 * n)) ∧
    (3 * t 0 = n ∧ 3 * t 1 = n ∧ 3 * t 2 = n)) ∨
  (6 * a = n ∧ 6 * b = n ∧ 3 * c = 2 * n ∧ T3z t a (2 * a) (3 * a)) ∨
  (10 * a = n ∧ 10 * b = 3 * n ∧ 10 * c = 6 * n ∧ T3z t (3 * a) (3 * a) (4 * a)) ∨
  (10 * a = n ∧ 10 * b = 2 * n ∧ 10 * c = 7 * n ∧ T3z t a a (8 * a))

instance (n a b c : ℤ) (t : Fin 3 → ℤ) : Decidable (NPrint n a b c t) := by unfold NPrint; infer_instance

def NPrintP (n a b c : ℤ) (t : Fin 3 → ℤ) : Prop :=
  NPrint n a b c t ∨ NPrint n a c b t ∨ NPrint n b a c t ∨ NPrint n b c a t ∨ NPrint n c a b t ∨ NPrint n c b a t

instance (n a b c : ℤ) (t : Fin 3 → ℤ) : Decidable (NPrintP n a b c t) := by unfold NPrintP; infer_instance

def tgtP (n a b c p q : ℕ) : Bool :=
  (List.range (p + 1)).all fun u0 => (List.range (p + 1)).all fun u1 => (List.range (q + 1)).all fun w0 =>
    (List.range (q + 1)).all fun w1 =>
      !(decide (u0 + u1 ≤ p) && decide (w0 + w1 ≤ q) && decide (0 < u0 + w0) && decide (0 < u1 + w1) &&
        decide (0 < (p - u0 - u1) + (q - w0 - w1))) ||
      decide (NPrintP (n : ℤ) a b c (tg a b u0 u1 (p - u0 - u1) w0 w1 (q - w0 - w1)))

theorem tgtP_sound {n a b c p q : ℕ} (h : tgtP n a b c p q = true) (u0 u1 u2 w0 w1 w2 : ℕ)
    (hu : u0 + u1 + u2 = p) (hw : w0 + w1 + w2 = q) (h0 : 0 < u0 + w0) (h1 : 0 < u1 + w1) (h2 : 0 < u2 + w2) :
    NPrintP (n : ℤ) a b c (tg a b u0 u1 u2 w0 w1 w2) := by
  simp only [tgtP, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
    decide_eq_true_eq, decide_eq_false_iff_not] at h
  have := h u0 (by omega) u1 (by omega) w0 (by omega) w1 (by omega)
  rcases this with hh | hh
  · exfalso
    have hc : (decide (u0 + u1 ≤ p) && decide (w0 + w1 ≤ q) && decide (0 < u0 + w0) && decide (0 < u1 + w1) &&
        decide (0 < (p - u0 - u1) + (q - w0 - w1))) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> omega
    rw [hc] at hh; simp at hh
  · have e1 : p - u0 - u1 = u2 := by omega
    have e2 : q - w0 - w1 = w2 := by omega
    rw [e1, e2] at hh
    exact hh

def finP (n a b c p q : ℕ) : Bool := !(survB2 n a b c p q) || tgtP n a b c p q

theorem finP_sound {n a b c p q : ℕ} {V : ℕ × ℕ × ℕ → Prop} (hconj : ConjTile n a b c p q V)
    (h : finP n a b c p q = true) : tgtP n a b c p q = true := by
  have hs : survB2 n a b c p q = true := by
    simp only [survB2, List.all_eq_true]
    intro k _; exact convB_of hconj k
  simpa [finP, hs] using h

def caseP (e M : ℕ) : Bool :=
  (List.range 10).all fun s => (List.range 11).all fun b => (List.range 10).all fun p => (List.range 10).all fun q =>
    !decide (0 < s ∧ 0 < b ∧ 3 ≤ p ∧ 0 < q ∧ q ≤ p ∧ Nat.gcd s b = 1 ∧ p * (e * s) + q * b = M * s ∧ e * s + b < M * s) ||
    finP (M * s) (e * s) b (M * s - e * s - b) p q

theorem caseP_4 : caseP 1 4 = true := by decide +kernel
theorem caseP_6 : caseP 1 6 = true := by decide +kernel
theorem caseP_10 : caseP 1 10 = true := by decide +kernel
theorem caseP_3_10 : caseP 3 10 = true := by decide +kernel

theorem caseP_sound {e M : ℕ} (h : caseP e M = true) {s b p q : ℕ} (hs : s < 10) (hb : b < 11) (hp : p < 10)
    (hq : q < 10) (g1 : 0 < s) (g2 : 0 < b) (g3 : 3 ≤ p) (g4 : 0 < q) (g5 : q ≤ p) (g6 : Nat.gcd s b = 1)
    (g7 : p * (e * s) + q * b = M * s) (g8 : e * s + b < M * s) :
    finP (M * s) (e * s) b (M * s - e * s - b) p q = true := by
  simp only [caseP, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  rcases h s hs b hb p hp q hq with hh | hh
  · exact absurd ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ hh
  · exact hh

theorem fam_genP {e M s n a b c p q : ℕ} {V : ℕ × ℕ × ℕ → Prop} (hcB : caseP e M = true) (hM : M ≤ 10) (he : 1 ≤ e)
    (ha_ : a = e * s) (hn_ : n = M * s) (hs0 : 0 < s) (hb0 : 0 < b) (hc0 : 0 < c) (hsum : a + b + c = n)
    (hg : Nat.gcd a (Nat.gcd b c) = 1) (hp3 : 3 ≤ p) (hq0 : 0 < q) (hqp : q ≤ p) (hpq : p * a + q * b = n)
    (hconj : ConjTile n a b c p q V) (u0 u1 u2 w0 w1 w2 : ℕ) (hu : u0 + u1 + u2 = p) (hw : w0 + w1 + w2 = q)
    (h0 : 0 < u0 + w0) (h1 : 0 < u1 + w1) (h2 : 0 < u2 + w2) :
    NPrintP (n : ℤ) a b c (tg a b u0 u1 u2 w0 w1 w2) := by
  have hcop := cop_s hsum ha_ hn_ hg
  subst ha_ hn_
  obtain ⟨hsq, hbM, hpe⟩ := bounds_fam hs0 hb0 hq0 hcop hpq
  have hpM : p < M := lt_of_le_of_lt (Nat.le_mul_of_pos_right p he) hpe
  have hcc : c = M * s - e * s - b := by omega
  have key := caseP_sound hcB (s := s) (b := b) (p := p) (q := q) (by omega) (by omega) (by omega) (by omega) hs0 hb0 hp3 hq0 hqp hcop hpq
    (by omega)
  have := tgtP_sound (finP_sound (hcc ▸ hconj) key) u0 u1 u2 w0 w1 w2 hu hw h0 h1 h2
  rw [hcc]; exact this


end T51dP
end Erdos634.Draft.LaczFormal4

#print axioms Erdos634.Draft.LaczFormal4.T51dP.fam_genP
#print axioms Erdos634.Draft.LaczFormal4.T51dP.caseP_3_10
