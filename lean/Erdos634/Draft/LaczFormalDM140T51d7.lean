-- Draft/LaczFormalDM140T51d7.lean -- Laczkovich (Discrete Math. 140 (1995)) Thm 5.1: `thm51_arith_reduction`, the whole ARITHMETIC reduction (A2 + A3 + A4).
--   Data (natural numbers, units pi/n, n the least common denominator): tile (a,b,c), a+b+c = n, gcd(a,b,c) = 1; target counts (p,q) with
--   p a + q b = n, p >= 3, q <= p, (p,q) /= (3,0); targets u_i a + w_i b; one vertex vector with x < z (and, if q = 0, a second with x' < y');
--   the conjugate-tiling data `ConjTile` (for every k prime to 2n; see `LaczFormalDM140T51d1`).
--   Conclusion: E1 (p = 4, q = 0, n = 4a: T isosceles right, a = pi/4; the printed "(vii) by Theorem 2.3 and Cor. 10 of [Combinatorica 1990]")
--   or the printed conclusion (i)-(vi) (`NOutP`, some ordering of the tile angles), or the residue `Resid`: the printed survivors
--   (4,6,14)/24, (4,2,18)/24 and the isosceles (4,10,10)/24 (not in the print), in either order of (b,c).
-- NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 5.1), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDM140T51d6

namespace Erdos634.Draft.LaczFormal4
namespace T51d

def Resid (n a b c : ℕ) : Prop :=
  24 * a = 4 * n ∧ ((24 * b = 6 * n ∧ 24 * c = 14 * n) ∨ (24 * b = 14 * n ∧ 24 * c = 6 * n) ∨
    (24 * b = 2 * n ∧ 24 * c = 18 * n) ∨ (24 * b = 18 * n ∧ 24 * c = 2 * n) ∨ (24 * b = 10 * n ∧ 24 * c = 10 * n))

def shapeB : Bool :=
  (List.range 6).all fun a => !decide (0 < a) ||
    (tgtB (6 * a) a a (4 * a) 6 0 && tgtB (6 * a) a (4 * a) a 6 0 && tgtB (6 * a) a (2 * a) (3 * a) 6 0 &&
      tgtB (6 * a) a (3 * a) (2 * a) 6 0)

theorem shapeB_true : shapeB = true := by decide +kernel

theorem shape_sound {a : ℕ} (ha : 0 < a) (ha5 : a ≤ 5) :
    tgtB (6 * a) a a (4 * a) 6 0 = true ∧ tgtB (6 * a) a (4 * a) a 6 0 = true ∧
    tgtB (6 * a) a (2 * a) (3 * a) 6 0 = true ∧ tgtB (6 * a) a (3 * a) (2 * a) 6 0 = true := by
  have h := shapeB_true
  simp only [shapeB, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, Bool.and_eq_true] at h
  rcases h a (by omega) with hh | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  · exact absurd ha hh
  · exact ⟨h1, h2, h3, h4⟩

theorem thm51_arith_reduction {n a b c p q : ℕ} {V : ℕ × ℕ × ℕ → Prop}
    (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hsum : a + b + c = n)
    (hg : Nat.gcd a (Nat.gcd b c) = 1) (hp : 3 ≤ p) (hqp : q ≤ p) (hnot : ¬ (p = 3 ∧ q = 0))
    (hpq : p * a + q * b = n) (hconj : ConjTile n a b c p q V)
    (u0 u1 u2 w0 w1 w2 : ℕ) (hu : u0 + u1 + u2 = p) (hw : w0 + w1 + w2 = q)
    (h0 : 0 < u0 + w0) (h1 : 0 < u1 + w1) (h2 : 0 < u2 + w2)
    (hvec1 : ∃ x y z v : ℕ, x < z ∧ (v = 1 ∨ v = 2) ∧ x * a + y * b + z * c = v * n ∧ V (x, y, z))
    (hvec2 : q = 0 → ∃ x y z v : ℕ, x < y ∧ (v = 1 ∨ v = 2) ∧ x * a + y * b + z * c = v * n ∧ V (x, y, z)) :
    (p = 4 ∧ q = 0 ∧ n = 4 * a ∧ T3z (tg a b u0 u1 u2 w0 w1 w2) a a (2 * a)) ∨
    NOutP (n : ℤ) a b c (tg a b u0 u1 u2 w0 w1 w2) ∨ Resid n a b c := by
  rcases a2_reduction hn ha hb hc hsum hg hp hqp hnot hpq hconj u0 u1 u2 w0 w1 w2 hu hw h0 h1 h2 with
    e1 | hN | ⟨hp6, hq0, hn6⟩
  · exact Or.inl e1
  · exact Or.inr (Or.inl hN)
  · subst hp6 hq0
    obtain ⟨hP, hV⟩ := conj_cdat ha hn6 hconj
    obtain ⟨x, y, z, v, hxz, hv, heq, hVx⟩ := hvec1
    obtain ⟨x', y', z', v', hxy', hv', heq', hVx'⟩ := hvec2 rfl
    have hCK := hV _ hVx
    have hCK' := hV _ hVx'
    obtain ⟨h5, hcase⟩ := case4_reduction ha hb hc hn6 hsum hg hP hxz hv heq hCK hxy' hv' heq' hCK'
    have hsh := shape_sound ha h5
    rcases hcase with ⟨s1, s2⟩ | ⟨s1, s2⟩ | ⟨s1, s2⟩ | ⟨s1, s2⟩ | hr
    · right; left; rw [hn6, s1, s2]; exact tgtB_sound hsh.1 u0 u1 u2 w0 w1 w2 hu hw h0 h1 h2
    · right; left; rw [hn6, s1, s2]; exact tgtB_sound hsh.2.1 u0 u1 u2 w0 w1 w2 hu hw h0 h1 h2
    · right; left; rw [hn6, s1, s2]; exact tgtB_sound hsh.2.2.1 u0 u1 u2 w0 w1 w2 hu hw h0 h1 h2
    · right; left; rw [hn6, s1, s2]; exact tgtB_sound hsh.2.2.2 u0 u1 u2 w0 w1 w2 hu hw h0 h1 h2
    · right; right; exact hr

end T51d
end Erdos634.Draft.LaczFormal4

#print axioms Erdos634.Draft.LaczFormal4.T51d.thm51_arith_reduction
