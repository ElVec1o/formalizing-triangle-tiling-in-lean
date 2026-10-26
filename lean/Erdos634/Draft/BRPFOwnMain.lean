import Mathlib
import Erdos634.Draft.BRPFOwn2

/-!
# BRPFOwnMain: the printed Theorem 42 (Beeson-Rosu v3), assembled on the OWN ROUTE (no `theoremP_6`)  (NOTE/UNAUDITED)

Credit: Michael Beeson and Rosu (arXiv 2607.23453 v3, Theorem 42), Paliy (first proof for primes), Snover-Waiveris-Williams, Laczkovich, Bonfioli, Zhang, Herdt.  Formalization debt, not progress on the /goal outcomes.

`OwnExclusion` is the exclusion half ("some triangle is N-tiled, N prime, N = 3 mod 4, N > 3, is impossible"); `prime_tilings_own_route_of` is the printed iff given the exclusion half and the converse `BRPFOwn1.prime_tilings_converse`.
The exclusion half on the own route is the build's assembly of the case tree with the own-route leaves (`BRPFMain1`, ...); it has landed: the headline is `BRPFOwnExcl.prime_tilings_own_route` (`own_exclusion`), whose dependency scan (2026-10-26 audit, `machinery/BRPF_OWN_ROUTE_SCAN.txt`) excludes `theoremP_6`, `rwStatement`, `basebeta_full_unc`.  WORDING: "own route" means free of those three theorems; it is NOT the printed Beeson-Rosu proof (the leaves are proved by the project's Row*/ThmIsoFull/R8F2to4Bridge/F1FreeProof machinery).
-/

namespace Erdos634.Draft.BRPFOwnMain

open Erdos634.Geometry

/-- the exclusion half of Theorem 42 -/
def OwnExclusion : Prop :=
  ∀ (N : ℕ) (D : CongruentDissection N), N.Prime → N % 4 = 3 → 3 < N → False

/-- **Theorem 42 (printed), given the exclusion half**: for `N` prime, some triangle is `N`-tiled iff `N = 2`, `N = 3` or `N = 1 (mod 4)` -/
theorem prime_tilings_own_route_of (F : OwnExclusion) {N : ℕ} (hN : N.Prime) :
    Nonempty (CongruentDissection N) ↔ (N = 2 ∨ N = 3 ∨ N % 4 = 1) := by
  constructor
  · rintro ⟨D⟩
    by_contra hcon
    push_neg at hcon
    obtain ⟨h2, h3, h1⟩ := hcon
    have hodd : N % 2 = 1 := by
      rcases hN.eq_two_or_odd with h | h
      · exact absurd h h2
      · exact h
    have h34 : N % 4 = 3 := by omega
    exact F N D hN h34 (by have := hN.two_le; omega)
  · exact Erdos634.Draft.BRPFOwn1.prime_tilings_converse hN

end Erdos634.Draft.BRPFOwnMain

#print axioms Erdos634.Draft.BRPFOwnMain.prime_tilings_own_route_of
