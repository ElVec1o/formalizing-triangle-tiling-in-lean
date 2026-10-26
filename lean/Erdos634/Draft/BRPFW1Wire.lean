import Mathlib
import Erdos634.Draft.BRPFH
import Erdos634.Draft.W1L5

/-!
# BRPFW1Wire: the paper's case chain for Theorem 42 with the four cited Laczkovich inputs taken from the UNRESTRICTED W1L theorems

NOTE, UNAUDITED.  Credit: Laczkovich (DM 140 Thms 4.1, 5.3; DCG 48 Thm 3.3), Michael Beeson and Rosu (arXiv 2607.23453 v3, Thm 42 and its proof; Thms 3, 4, 7, 9), Beeson-Zhang, Bonfioli, Paliy, Herdt.
Formalization debt, not progress on the /goal outcomes.

`BRPFF.prime_tilings_paper_chain` / `BRPFH.prime_tilings_paper_chain_cited` dispatch on the case tree (equilateral: Thm 3; isosceles: `table3_irr` or Thm 7c; non-isosceles commensurable: Thm 4;
non-isosceles incommensurable: Thm 9; shape leaves `BRPFH.rem_leaves`) and use the cited inputs `CitedThm3/4/7c/9`, which carry the hypotheses "N prime, N = 3 (mod 4), N > 3".
Here the inputs are the UNRESTRICTED printed statements `W1Thm3/4/7c/9` (any `N`, any `CongruentDissection`; their proofs are the W1L1-W1L3 theorems, not `theoremP_6`).  They are used through the restriction maps
`citedThmX_of_w1` (a restricted statement is a special case of the unrestricted one).  The `_of` version takes the four unrestricted statements as arguments, so the leaves visibly use exactly them; the plain version
instantiates them with the W1L proofs (hypothesis-free).  Thm 7c: the printed Thm 7 commensurable half (reptile, or `gamma = pi/2` with `T = (beta, beta, 2 alpha)`) is exactly `W1Thm7c`; here it is proved from the
existing `table3_full` (Lean), so the chain does not wait for the import of Beeson's Table 3.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.Draft.TheoremPConditional Erdos634.Draft.BRPFF
open Erdos634.Draft.W1L1 Erdos634.Draft.W1L2 Erdos634.Draft.W1L3

namespace Erdos634.Draft.BRPFW1Wire

/-- The chain, relative to the four UNRESTRICTED printed statements. -/
theorem prime_tilings_paper_chain_unrestricted_of (c3 : W1Thm3) (c4 : W1Thm4) (c7 : W1Thm7c) (c9 : W1Thm9)
    (N : ℕ) (D : CongruentDissection N) : Excl N :=
  Erdos634.Draft.BRPFH.prime_tilings_paper_chain_cited (citedThm3_of_w1 c3) (citedThm4_of_w1 c4)
    (citedThm7c_of_w1 c7) (citedThm9_of_w1 c9) N D

/-- **The paper's case chain, unrestricted inputs, hypothesis-free.** -/
theorem prime_tilings_paper_chain_unrestricted (N : ℕ) (D : CongruentDissection N) : Excl N :=
  prime_tilings_paper_chain_unrestricted_of w1_thm3 w1_thm4 w1_thm7c w1_thm9 N D

/-- **Printed Theorem 42 (prime `N`) through the chain with unrestricted inputs.** -/
theorem prime_tilings_paper_main_unrestricted {N : ℕ} (hN : N.Prime) :
    Nonempty (CongruentDissection N) ↔ (N = 2 ∨ N = 3 ∨ N % 4 = 1) :=
  paper_chain_implies_main prime_tilings_paper_chain_unrestricted hN

/-- non-vacuity of the chain's hypotheses: the unrestricted inputs are satisfiable (each has a real dissection witness in `W1L4`/`W1L4b`),
and the chain's conclusion is consistent with a real tiling (`N = 2`). -/
theorem chain_main_two : Nonempty (CongruentDissection 2) :=
  (prime_tilings_paper_main_unrestricted Nat.prime_two).2 (Or.inl rfl)

end Erdos634.Draft.BRPFW1Wire

#print axioms Erdos634.Draft.BRPFW1Wire.prime_tilings_paper_chain_unrestricted
#print axioms Erdos634.Draft.BRPFW1Wire.prime_tilings_paper_main_unrestricted
#print axioms Erdos634.Draft.BRPFW1Wire.chain_main_two
