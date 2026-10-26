-- Draft/LaczFormalDM140T51c4.lean (audit CH4 N1: header text shared with c1) -- Laczkovich (Discrete Math. 140 (1995) 79-94) Thm 5.1, proof step S8, ingredient A4b:
--   the FINITE CHECK of the printed text (p. 92): "using (5) and (6) with k = 5, 7, 11 or 13, one can check that if a/n = 1/3 or 1/6
--   and n = 18, 24 or 30, then each triple a/n, b/n, c/n is impossible or leads to one of (i)-(vii), except the triples
--   (4/24, 6/24, 14/24) and (4/24, 2/24, 18/24)."
-- Encoding (all natural numbers, no fractions): {k a / n} = (k a mod n)/n, 1 - {k a/n} = (n - k a mod n)/n.
--   vertex equation of the tiling (proof of Thm 4.1): x a + y b + z c = v n, x < z, min(x,y) = 0, v in {1,2};
--   (5) (k = 1 mod 6): x{ka/n} + y{kb/n} + z{kc/n} = v',  v' in {1,2};   (6) (k = 5 mod 6): the same with 1-{.};
--   k ranges over {5,7,11,13} with gcd(k, 2n) = 1 (so k = 5 is unavailable for n = 30).
-- "Leads to one of (i)-(vii)": the tile triple (a,b,c)/n, as an unordered triple, is a multiple-of-pi/6 triple (case (i), T = tile, T has
--   angles multiples of pi/6 by (4)) or one of the tile triples of (iii)-(vii) (case (ii) only gives the 30-60-90 tile here).
-- PRINTED-TEXT NOTES (docstrings below): (a) the value list for a/n contains 1/5 (Lemma 5.2 excludes it, irrelevant here, a/n in {1/3,1/6});
--   (b) "one of the numbers 12 and 30 is a common denominator" reads n = 24 or 30 (12 | 24); (c) for an ISOSCELES tile b = c the check leaves
--   one further triple (1/6, 5/12, 5/12) that the print does not list: its only surviving vertex equation is x,y,z = 1,0,2, i.e. the
--   angle sum a + 2c = pi itself (no information); for b < c (WLOG, names of beta, gamma are free) the residue is exactly the two printed ones.
-- NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 5.1), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDM140T51c3

namespace Erdos634.Draft.LaczFormal4
namespace T51c

theorem checkB_sound {n a b : ℕ} (h : checkB n = true) (ha : a < n + 1) (hb : b < n + 1) (h3 : 3 * a = n ∨ 6 * a = n)
    (ha0 : 0 < a) (hb0 : 0 < b) (hab : a + b < n) (hbc : b ≤ n - a - b) (hs : survB n a b (n - a - b) = true) :
    known n a b (n - a - b) = true ∨ resid n a b (n - a - b) = true := by
  simp only [checkB, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
    Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at h
  have := h a ha b hb
  rcases this with ((h1 | h1) | h1) | h1
  · exfalso
    have hcond : ((3 * a == n || 6 * a == n) && decide (0 < a) && decide (0 < b) && decide (a + b < n) &&
        decide (b ≤ n - a - b)) = true := by
      rcases h3 with h3 | h3 <;> simp [h3, ha0, hb0, hab, hbc]
    rw [hcond] at h1; exact absurd h1 (by decide)
  · simp [hs] at h1
  · exact Or.inl h1
  · exact Or.inr h1

/-- **Laczkovich Thm 5.1, S8 finite check.**  Let n in {18,24,30}, a/n in {1/3,1/6}, b <= c positive with a+b+c = n, and suppose the
vertex equation with (5),(6) at k = 5,7,11,13 is solvable.  Then the tile triple is one of (i)-(vii) (`known`) or is the printed
survivor (4,6,14)/24 or (4,2,18)/24, or the isosceles extra (4,10,10)/24. -/
theorem thm51_finite_check {n a b c : ℕ} (hn : n = 18 ∨ n = 24 ∨ n = 30) (h3 : 3 * a = n ∨ 6 * a = n)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hs : a + b + c = n) (hbc : b ≤ c) (h : Surv n a b c) :
    known n a b c = true ∨ (n = 24 ∧ a = 4 ∧ ((b = 6 ∧ c = 14) ∨ (b = 2 ∧ c = 18) ∨ (b = 10 ∧ c = 10))) := by
  have hc' : c = n - a - b := by omega
  subst hc'
  have hsb := surv_imp ha hb hc h
  have hck : checkB n = true := by rcases hn with rfl | rfl | rfl; exacts [check18, check24, check30]
  rcases checkB_sound hck (by omega) (by omega) h3 ha hb (by omega) hbc hsb with h1 | h1
  · exact Or.inl h1
  · right; simp [resid] at h1; omega

/-- With b < c (the names of beta, gamma are free) the residue is exactly the two printed survivors. -/
theorem thm51_finite_check_strict {n a b c : ℕ} (hn : n = 18 ∨ n = 24 ∨ n = 30) (h3 : 3 * a = n ∨ 6 * a = n)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hs : a + b + c = n) (hbc : b < c) (h : Surv n a b c) :
    known n a b c = true ∨ (n = 24 ∧ a = 4 ∧ ((b = 6 ∧ c = 14) ∨ (b = 2 ∧ c = 18))) := by
  rcases thm51_finite_check hn h3 ha hb hc hs hbc.le h with h1 | ⟨h1, h2, h3 | h3 | ⟨h3, h4⟩⟩
  · exact Or.inl h1
  · exact Or.inr ⟨h1, h2, Or.inl h3⟩
  · exact Or.inr ⟨h1, h2, Or.inr h3⟩
  · omega

/-- The exact residue list, computed: the unknown triples with b <= c over all n, a. -/
def residueList : List (ℕ × ℕ × ℕ × ℕ) :=
  ([18, 24, 30].flatMap fun n => ([n / 3, n / 6].flatMap fun a => (List.range n).filterMap fun b =>
    if 0 < b ∧ a + b < n ∧ b ≤ n - a - b ∧ survB n a b (n - a - b) = true ∧ known n a b (n - a - b) = false
    then some (n, a, b, n - a - b) else none))

/-- Computed (by `decide`): the residue is exactly (4,6,14)/24, (4,2,18)/24 (b < c) and the isosceles (4,10,10)/24. -/
theorem residueList_eq : residueList = [(24, 4, 2, 18), (24, 4, 6, 14), (24, 4, 10, 10)] := by decide +kernel

/-- Non-vacuity: the three residue triples satisfy the equations (witnesses x,y,z,v). -/
theorem surv_witness_4_6_14 : Surv 24 4 6 14 := ⟨0, 1, 3, 2, by decide⟩
theorem surv_witness_4_2_18 : Surv 24 4 2 18 := ⟨0, 3, 1, 1, by decide⟩
theorem surv_witness_4_10_10 : Surv 24 4 10 10 := ⟨1, 0, 2, 1, by decide⟩
/-- Negative control: the searcher rejects triples without a solution (it is not constantly true). -/
theorem survB_ctl : survB 24 4 7 13 = false := by decide +kernel

end T51c
end Erdos634.Draft.LaczFormal4
