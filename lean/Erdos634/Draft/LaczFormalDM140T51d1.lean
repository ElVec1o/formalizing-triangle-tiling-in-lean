-- Draft/LaczFormalDM140T51d1.lean -- Laczkovich (Discrete Math. 140 (1995)) Thm 5.1, arithmetic side: the conjugate-tiling interface
--   `ConjTile` (what "the conjugate tiling belonging to k" gives, in units pi/n, as a hypothesis on naturals) and the target-check
--   machinery `tgtB`.
--   Reading of the print (p. 90-91): n is the least common denominator (gcd(a,b,c) = 1, a+b+c = n), the tile angles are a,b,c over n, the
--   target (triangle T) has angles u_i a + w_i b (sums p = sum u, q = sum w, p a + q b = n).  For k prime to 2n the conjugate tiling has tile angles
--   a',b',c' = {ka/n},{kb/n},{kc/n} (eta = +1) or their complements 1-{.} (eta = -1), both are the angles of a triangle (sum n),
--   the conjugate target has p a' + q b' = n (angle sum), and every vertex equation of the tiling stays an equation with
--   right side n or 2n (the conjugate vertex sums).  `ConjTile` is exactly this (the content of `TriConjData`/C1-C5 of THM51_PLAN).
-- NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 5.1), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDM140T51d0
import Erdos634.Draft.LaczFormalLem52

namespace Erdos634.Draft.LaczFormal4
namespace T51d

/-- conjugate angle numerator: `{k a/n} n` (`eta = true`) or `n - {k a / n} n`. -/
def cj (n k a : ℕ) (η : Bool) : ℕ := if η then k * a % n else n - k * a % n

/-- The conjugate tiling data (hypothesis interface) for tile `(a,b,c)/n`, target counts `(p,q)`, and the set `V` of vertex vectors. -/
def ConjTile (n a b c p q : ℕ) (V : ℕ × ℕ × ℕ → Prop) : Prop :=
  ∀ k : ℕ, Nat.Coprime k (2 * n) → ∃ η : Bool,
    0 < cj n k a η ∧ 0 < cj n k b η ∧ 0 < cj n k c η ∧ cj n k a η + cj n k b η + cj n k c η = n ∧
    p * cj n k a η + q * cj n k b η = n ∧
    ∀ v, V v → (v.1 * cj n k a η + v.2.1 * cj n k b η + v.2.2 * cj n k c η = n ∨
      v.1 * cj n k a η + v.2.1 * cj n k b η + v.2.2 * cj n k c η = 2 * n)

theorem far_of {n r s p : ℕ} (hp : 3 ≤ p) (hlt : r < n) (hs : s = r ∨ s = n - r) (h : p * s ≤ n) :
    3 * r ≤ n ∨ 2 * n ≤ 3 * r := by
  have h3 : 3 * s ≤ n := le_trans (Nat.mul_le_mul_right s hp) h
  rcases hs with rfl | rfl
  · left; exact h3
  · right; omega

/-- From `ConjTile` and `p >= 3`: the hypothesis of Lemma 5.2 for the angle `a` (`{ka/n} <= 1/3` or `>= 2/3`). -/
theorem far_a {n a b c p q : ℕ} {V : ℕ × ℕ × ℕ → Prop} (hn : 0 < n) (hp : 3 ≤ p) (h : ConjTile n a b c p q V) :
    ∀ k : ℕ, Nat.Coprime k (2 * n) → 3 * ((k * a) % n) ≤ n ∨ 2 * n ≤ 3 * ((k * a) % n) := by
  intro k hk
  obtain ⟨η, -, -, -, -, h5, -⟩ := h k hk
  have hlt := Nat.mod_lt (k * a) hn
  have hs : cj n k a η = k * a % n ∨ cj n k a η = n - k * a % n := by cases η <;> simp [cj]
  exact far_of hp hlt hs (by omega)

/-- Target check: all decompositions `(u_i, w_i)` of `(p, q)` into three positive-total slots give `NOutP`. -/
def tg (a b u0 u1 u2 w0 w1 w2 : ℕ) : Fin 3 → ℤ :=
  ![((u0 * a + w0 * b : ℕ) : ℤ), ((u1 * a + w1 * b : ℕ) : ℤ), ((u2 * a + w2 * b : ℕ) : ℤ)]

def tgtB (n a b c p q : ℕ) : Bool :=
  (List.range (p + 1)).all fun u0 => (List.range (p + 1)).all fun u1 => (List.range (q + 1)).all fun w0 =>
    (List.range (q + 1)).all fun w1 =>
      !(decide (u0 + u1 ≤ p) && decide (w0 + w1 ≤ q) && decide (0 < u0 + w0) && decide (0 < u1 + w1) &&
        decide (0 < (p - u0 - u1) + (q - w0 - w1))) ||
      decide (NOutP (n : ℤ) a b c (tg a b u0 u1 (p - u0 - u1) w0 w1 (q - w0 - w1)))

theorem tgtB_sound {n a b c p q : ℕ} (h : tgtB n a b c p q = true) (u0 u1 u2 w0 w1 w2 : ℕ)
    (hu : u0 + u1 + u2 = p) (hw : w0 + w1 + w2 = q) (h0 : 0 < u0 + w0) (h1 : 0 < u1 + w1) (h2 : 0 < u2 + w2) :
    NOutP (n : ℤ) a b c (tg a b u0 u1 u2 w0 w1 w2) := by
  simp only [tgtB, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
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

end T51d
end Erdos634.Draft.LaczFormal4

#print axioms Erdos634.Draft.LaczFormal4.T51d.far_a
#print axioms Erdos634.Draft.LaczFormal4.T51d.tgtB_sound
