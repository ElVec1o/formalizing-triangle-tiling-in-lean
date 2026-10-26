-- Draft/LaczFormalDM140T51c3.lean (audit CH4 N1: header text shared with c1) -- Laczkovich (Discrete Math. 140 (1995) 79-94) Thm 5.1, proof step S8, ingredient A4b:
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
import Erdos634.Draft.LaczFormalDM140T51c2

namespace Erdos634.Draft.LaczFormal4
namespace T51c

theorem check30 : checkB 30 = true := by decide +kernel

end T51c
end Erdos634.Draft.LaczFormal4
