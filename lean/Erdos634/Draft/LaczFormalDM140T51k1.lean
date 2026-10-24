-- Draft/LaczFormalDM140T51k1.lean -- Laczkovich (Discrete Math. 140 (1995)) Thm 5.1 (iii): the EXACT set of conjugate-admissible triples (pi/3, beta, gamma) of a tile
--   whose three target corners are pi/3 (corner count (3,0)).  Pen-and-paper: internal working notes.
--   Condition `adm n b` (beta = b*pi/n, 3 | n, 0 < b, 3b < 2n): for every k prime to 2n, the conjugate tile (1/3, {kb/n}, {kc/n}) is a triangle:
--     k = 1 (mod 3) => 0 < {kb/n} < 2/3 ;  k = 2 (mod 3) => {kb/n} > 1/3   (uses only the equilateral target, NOT the vertex equation (0,3,3;2)).
--   `adm_survivors`: for 3 | n <= 126 every admissible b/n is one of 1/30, 1/12, 1/6, 7/30, 1/3, 13/30, 1/2, 7/12, 19/30 (the printed (iii) list plus the equilateral tile).
--   The range n <= 126 is the finite part; the rest is the hand argument (Breusch) in the notes.  Standard axioms, no sorry.
--   STATUS (header refreshed 2026-10-24, comment-only): the 'hand argument (Breusch)' for n > 126 is NOW formalized: `T51m.thm51_case_iii_exact` (Draft/LaczFormalDM140T51m1/m2.lean) proves
--   T51k.adm n b => known n b for ALL n by an elementary Euclid-type argument (`exists_unit_two_mod_three`).  This file supplies only the finite part n <= 126.
-- NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 5.1, Lemma 5.2), Beeson-Zhang.
namespace Erdos634.Draft.LaczFormal4
namespace T51k

def adm (n b : Nat) : Bool :=
  (List.range (2 * n)).all fun k =>
    !(Nat.gcd k (2 * n) == 1) ||
    (if k % 3 == 1 then decide (0 < (k * b) % n) && decide (3 * ((k * b) % n) < 2 * n)
     else if k % 3 == 2 then decide (n < 3 * ((k * b) % n)) else true)

def known (n b : Nat) : Bool :=
  [(1,30),(1,12),(1,6),(7,30),(1,3),(13,30),(1,2),(7,12),(19,30)].any fun p => b * p.2 == p.1 * n

def surv (N : Nat) : Bool :=
  (List.range (N / 3 + 1)).all fun j =>
    let n := 3 * j
    (List.range (n + 1)).all fun b =>
      !(decide (0 < n) && decide (0 < b) && decide (3 * b < 2 * n) && adm n b) || known n b

theorem surv126 : surv 126 = true := by decide +kernel

theorem adm_survivors {n b : Nat} (hn : 3 ∣ n) (hn0 : 0 < n) (hn1 : n ≤ 126) (hb0 : 0 < b) (hb : 3 * b < 2 * n)
    (h : adm n b = true) : known n b = true := by
  have h0 := surv126
  obtain ⟨j, rfl⟩ := hn
  simp only [surv, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
    decide_eq_true_eq] at h0
  have := h0 j (by omega) b (by omega)
  rcases this with h1 | h1
  · exfalso
    have : (decide (0 < 3 * j) && decide (0 < b) && decide (3 * b < 2 * (3 * j)) && adm (3 * j) b) = true := by
      simp [hn0, hb0, hb, h]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this h1
    rw [show (3 * j) = 3 * j from rfl] at h1
    simp_all
  · exact h1

end T51k
end Erdos634.Draft.LaczFormal4
