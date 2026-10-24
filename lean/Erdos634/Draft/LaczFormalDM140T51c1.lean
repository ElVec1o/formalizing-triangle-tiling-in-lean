-- Draft/LaczFormalDM140T51c1.lean -- Laczkovich (Discrete Math. 140 (1995) 79-94) Thm 5.1, proof step S8, ingredient A4b:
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
import Mathlib

namespace Erdos634.Draft.LaczFormal4

namespace T51c

/-- the sum in (5) (k = 1 mod 6) resp. (6) (otherwise), scaled by n. -/
def sumK (n a b c x y z k : ℕ) : ℕ :=
  if k % 6 = 1 then x * (k * a % n) + y * (k * b % n) + z * (k * c % n)
  else x * (n - k * a % n) + y * (n - k * b % n) + z * (n - k * c % n)

def okk (n a b c x y z k : ℕ) : Prop :=
  Nat.gcd k (2 * n) = 1 → sumK n a b c x y z k = n ∨ sumK n a b c x y z k = 2 * n

instance (n a b c x y z k : ℕ) : Decidable (okk n a b c x y z k) := by unfold okk; infer_instance

/-- equations (5), (6) at k = 5, 7, 11, 13 (those prime to 2n). -/
def Eq56 (n a b c x y z : ℕ) : Prop :=
  okk n a b c x y z 5 ∧ okk n a b c x y z 7 ∧ okk n a b c x y z 11 ∧ okk n a b c x y z 13

instance (n a b c x y z : ℕ) : Decidable (Eq56 n a b c x y z) := by unfold Eq56; infer_instance

/-- The finite problem: tile angles a, b, c (over n), a vertex equation x a + y b + z c = v n with x < z, min(x,y) = 0, v in {1,2},
satisfying (5),(6) for k = 5,7,11,13. -/
def Surv (n a b c : ℕ) : Prop :=
  ∃ x y z v : ℕ, x < z ∧ (x = 0 ∨ y = 0) ∧ (v = 1 ∨ v = 2) ∧ x * a + y * b + z * c = v * n ∧ Eq56 n a b c x y z

/-- executable search: x, y <= 2n (forced by x a <= v n), z solved from the equation. -/
def survB (n a b c : ℕ) : Bool :=
  (List.range (2 * n + 1)).any fun x => (List.range (2 * n + 1)).any fun y => [1, 2].any fun v =>
    (x == 0 || y == 0) && decide (x * a + y * b ≤ v * n) && ((v * n - (x * a + y * b)) % c == 0) &&
      decide (x < (v * n - (x * a + y * b)) / c) &&
      decide (Eq56 n a b c x y ((v * n - (x * a + y * b)) / c))

theorem surv_imp {n a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : Surv n a b c) : survB n a b c = true := by
  obtain ⟨x, y, z, v, hxz, hxy, hv, heq, hE⟩ := h
  have hvn : v * n ≤ 2 * n := by rcases hv with rfl | rfl <;> omega
  have hxa : x ≤ x * a := Nat.le_mul_of_pos_right x ha
  have hyb : y ≤ y * b := Nat.le_mul_of_pos_right y hb
  have hzc : z * c = v * n - (x * a + y * b) := by omega
  have hz : (v * n - (x * a + y * b)) / c = z := by rw [← hzc]; exact Nat.mul_div_cancel z hc
  have hmod : (v * n - (x * a + y * b)) % c = 0 := by rw [← hzc]; exact Nat.mul_mod_left z c
  simp only [survB, List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  refine ⟨x, by omega, y, by omega, v, by rcases hv with rfl | rfl <;> simp, ?_⟩
  rw [hz]
  refine ⟨⟨⟨⟨?_, by omega⟩, hmod⟩, hxz⟩, hE⟩
  rcases hxy with h | h <;> simp [h]

/-- Bool membership of a scaled angle triple: (a,b,c)/n equals (p,q,r)/120 up to order. -/
def tri (n a b c p q r : ℕ) : Bool :=
  (120 * a == p * n && 120 * b == q * n && 120 * c == r * n) ||
  (120 * a == p * n && 120 * c == q * n && 120 * b == r * n) ||
  (120 * b == p * n && 120 * a == q * n && 120 * c == r * n) ||
  (120 * b == p * n && 120 * c == q * n && 120 * a == r * n) ||
  (120 * c == p * n && 120 * a == q * n && 120 * b == r * n) ||
  (120 * c == p * n && 120 * b == q * n && 120 * a == r * n)

/-- tile triples (in units pi/120) that "lead to one of (i)-(vii)": (i)/(ii) with T a multiple-of-pi/6 triangle:
(20,20,80), (20,40,60), (40,40,40); (iii) (10,40,70), (4,40,76), (28,40,52); (v) (12,36,72); (vi) (12,24,84);
(vii) (15,30,75), (30,40,50), (10,30,80). -/
def known (n a b c : ℕ) : Bool :=
  tri n a b c 20 20 80 || tri n a b c 20 40 60 || tri n a b c 40 40 40 || tri n a b c 10 40 70 ||
  tri n a b c 4 40 76 || tri n a b c 28 40 52 || tri n a b c 12 36 72 || tri n a b c 12 24 84 ||
  tri n a b c 15 30 75 || tri n a b c 30 40 50 || tri n a b c 10 30 80

/-- the two printed survivors (4,6,14)/24 and (4,2,18)/24, and the isosceles extra (4,10,10)/24 (see header). -/
def resid (n a b c : ℕ) : Bool :=
  (n == 24 && a == 4 && ((b == 6 && c == 14) || (b == 2 && c == 18) || (b == 10 && c == 10)))

/-- the whole finite check for one n (a in {n/3, n/6}, b <= c WLOG), as an executable Bool. -/
def checkB (n : ℕ) : Bool :=
  (List.range (n + 1)).all fun a => (List.range (n + 1)).all fun b =>
    !((3 * a == n || 6 * a == n) && decide (0 < a) && decide (0 < b) && decide (a + b < n) && decide (b ≤ n - a - b)) ||
    !survB n a b (n - a - b) || known n a b (n - a - b) || resid n a b (n - a - b)

theorem check18 : checkB 18 = true := by decide +kernel
end T51c
end Erdos634.Draft.LaczFormal4
