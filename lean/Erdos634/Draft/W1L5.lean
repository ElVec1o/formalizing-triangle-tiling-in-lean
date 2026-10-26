import Mathlib
import Erdos634.Draft.W1L1
import Erdos634.Draft.W1L2
import Erdos634.Draft.W1L3
import Erdos634.Draft.BRPFI

/-!
# W1L5: the four printed Laczkovich-based inputs of Beeson-Rosu (Thms 3, 4, 7c, 9) UNRESTRICTED, and the paper's chain run on them

NOTE, UNAUDITED.  Credit: Laczkovich, Beeson, Beeson-Rosu, Beeson-Zhang, Bonfioli, Paliy, Herdt.  Formalization debt, not progress on the /goal outcomes.
`w1_all` states the four unrestricted theorems together; `prime_tilings_paper_main_W1` is the printed Theorem 42 (primes) obtained from the paper's own case tree
with the four cited inputs supplied by the UNRESTRICTED W1L theorems (through the trivial restriction maps `citedThmX_of_w1`).
-/

namespace Erdos634.Draft.W1L5
open Erdos634.Draft.W1L1 Erdos634.Draft.W1L2 Erdos634.Draft.W1L3

theorem w1_all : W1L2.W1Thm3 ∧ W1L1.W1Thm4 ∧ W1L1.W1Thm7c ∧ W1L3.W1Thm9 :=
  ⟨W1L2.w1_thm3, W1L1.w1_thm4, W1L1.w1_thm7c, W1L3.w1_thm9⟩

theorem prime_tilings_paper_main_W1 {N : ℕ} (hN : N.Prime) :
    Nonempty (Erdos634.Geometry.CongruentDissection N) ↔ (N = 2 ∨ N = 3 ∨ N % 4 = 1) :=
  Erdos634.Draft.BRPFH.prime_tilings_paper_main_cited (W1L2.citedThm3_of_w1 W1L2.w1_thm3)
    (W1L1.citedThm4_of_w1 W1L1.w1_thm4) (W1L1.citedThm7c_of_w1 W1L1.w1_thm7c)
    (W1L3.citedThm9_of_w1 W1L3.w1_thm9) hN

end Erdos634.Draft.W1L5

#print axioms Erdos634.Draft.W1L5.w1_all
#print axioms Erdos634.Draft.W1L5.prime_tilings_paper_main_W1
