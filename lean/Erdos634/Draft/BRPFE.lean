import Mathlib
import Erdos634.Draft.BeesonMap25a

/-!
# BRPF E: the printed main theorem of Beeson-Rosu (Theorem 42) as `prime_tilings_main`

NOTE, UNAUDITED.  Credit: Michael Beeson and Rosu (arXiv 2607.23453 v3, Theorem 42), Paliy (first proof for primes), Bonfioli (`theoremP_6`), Laczkovich, Zhang, Herdt.
Formalization debt, not progress on the /goal outcomes.

Printed: for `N` prime, some triangle can be cut into `N` congruent triangles iff `N = 2`, `N = 3` or `N = 1 (mod 4)`.
(Audit pass 2, 2026-10-26: the cited Thms 3/4/7c/9 used by the paper chain in `BRPFF`..`BRPFI` are proved from `theoremP_6` in prime-restricted form, not re-derived from the Laczkovich classification.)
`prime_tilings_main` is `BeesonMap25a.r_t42`: NO cited-input hypotheses.  Its exclusion half is proved by `TheoremP6.theoremP_6` (our route), NOT by the paper's own case chain
(Cor 8, Thms 3/4/7/9, 19-22, 37, 41), which still depends on the Laczkovich classification statements missing from Lean (see `internal notes`/`LACZ_CITED`) and on the run
lemmas 32-34.  The paper-route pieces now in Lean: `BRPFA` (L39, T41 v3), `BRPFB` (L36), `BRPFC` (L35 with (6)), `BRPFD` (L40), `BeesonMap31c.thm37_j1`, `BeesonMap31e.r_t41_unc`,
`BeesonMap36.wit_thm19_264` ff. (Thms 19-22), `BeesonMap35.cor8`.
-/

namespace Erdos634.Draft.BRPFE

open Erdos634.Geometry

theorem prime_tilings_main {N : ℕ} (hN : N.Prime) :
    Nonempty (CongruentDissection N) ↔ (N = 2 ∨ N = 3 ∨ N % 4 = 1) :=
  Erdos634.Draft.BeesonMap25a.r_t42 hN

theorem prime_tilings_main_wit : Nonempty (CongruentDissection 2) ∧ Nonempty (CongruentDissection 3) ∧
    Nonempty (CongruentDissection 13) ∧ ¬ Nonempty (CongruentDissection 7) :=
  Erdos634.Draft.BeesonMap25a.r_t42_wit

end Erdos634.Draft.BRPFE

#print axioms Erdos634.Draft.BRPFE.prime_tilings_main
