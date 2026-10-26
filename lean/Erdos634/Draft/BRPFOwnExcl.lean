import Mathlib
import Erdos634.Draft.BRPFOwnMain
import Erdos634.Draft.BRPFOwn3
import Erdos634.Draft.BRPFMain1
import Erdos634.Draft.BRPFW1Wire

/-!
# BRPFOwnExcl: the own-route exclusion `OwnExclusion` assembled from the case tree (no theoremP_6 / rwStatement / basebeta_full_unc)

NOTE, UNAUDITED.  Credit: Michael Beeson and Rosu (arXiv 2607.23453 v3, Thm 42 and its proof), Beeson (Table 1, [3] Thms 16, 22, 26), Laczkovich (DM 140 Thms 4.1, 5.3), Bonfioli, Zhang, Paliy, Herdt.
Formalization debt, not progress on the /goal outcomes.

`BRPFF.prime_tilings_paper_chain` with: cited inputs Thm 3/4/7c/9 from the UNRESTRICTED W1 theorems (`w1_thm3/4/7c/9`), leaves iso5/iso7/g1a from `BRPFOwn3`,
iso6/g1b from `BRPFMain1`, reptile from `reptile_leaf`, and the remaining leaves (iso2-4, g2a-d) from `BRPFH.rem_leaves` (scanned clean).
-/

open Erdos634.Geometry Erdos634.Draft.BRPFF Erdos634.Draft.W1L1 Erdos634.Draft.W1L2 Erdos634.Draft.W1L3

namespace Erdos634.Draft.BRPFOwnExcl

theorem own_leaves : Leaves :=
  ⟨fun N D hs => reptile_leaf N D hs,
   Erdos634.Draft.BRPFH.rem_leaves.iso2, Erdos634.Draft.BRPFH.rem_leaves.iso3, Erdos634.Draft.BRPFH.rem_leaves.iso4,
   Erdos634.Draft.BRPFOwn3.leaf_iso5_own, Erdos634.Draft.BRPFMain1.leaf_iso6_own, Erdos634.Draft.BRPFOwn3.leaf_iso7_own,
   Erdos634.Draft.BRPFOwn3.leaf_g1a_own, Erdos634.Draft.BRPFMain1.leaf_g1b_own,
   Erdos634.Draft.BRPFH.rem_leaves.g2a, Erdos634.Draft.BRPFH.rem_leaves.g2b, Erdos634.Draft.BRPFH.rem_leaves.g2c,
   Erdos634.Draft.BRPFH.rem_leaves.g2d⟩

theorem own_chain (N : ℕ) (D : CongruentDissection N) : Excl N :=
  prime_tilings_paper_chain (citedThm3_of_w1 w1_thm3) (citedThm4_of_w1 w1_thm4) (citedThm7c_of_w1 w1_thm7c)
    (citedThm9_of_w1 w1_thm9) own_leaves N D

theorem own_exclusion : Erdos634.Draft.BRPFOwnMain.OwnExclusion :=
  fun N D hp h4 h3 => own_chain N D hp h4 h3

theorem prime_tilings_own_route {N : ℕ} (hN : N.Prime) :
    Nonempty (CongruentDissection N) ↔ (N = 2 ∨ N = 3 ∨ N % 4 = 1) :=
  Erdos634.Draft.BRPFOwnMain.prime_tilings_own_route_of own_exclusion hN

end Erdos634.Draft.BRPFOwnExcl

#print axioms Erdos634.Draft.BRPFOwnExcl.own_exclusion
#print axioms Erdos634.Draft.BRPFOwnExcl.prime_tilings_own_route
