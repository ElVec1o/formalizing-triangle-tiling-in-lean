import Erdos634.Draft.ISUMain

/-!
# Beeson, "Tilings of an isosceles triangle" (arXiv 1206.1974 v7), Theorem 12.11 (no 37-tiling, `gamma = 2 pi/3`)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974 v7, Thm 12.11; arXiv 1206.2229), Laczkovich (DCG 48 (2012)),
Beeson-Zhang, Paliy (primes).  Formalization debt, not progress on the /goal outcomes.

Printed statement: there is no `37`-tiling of an isosceles triangle with base angles `alpha` using a tile with
`gamma = 2 pi/3` (`alpha` not a rational multiple of `pi`, the standing hypothesis H1 of the isosceles paper).
Beeson proves it by Theorem 12.10 and a boundary argument at `B`.  Here it is a CORNER of the project's
`ISUMain.thmIso_unrestricted_angles` (every PRIME `N`, any non-equilateral target with two equal angles, tile
`(alpha, pi/3 - alpha, 2 pi/3)`, `alpha` not in `Q pi`): `37` is prime.  So this is NOT Beeson's proof.
Hypotheses witnessed (all but primality) by the certified 2673-tiling (`G3CIsoControl`, `2673 = 3^5 * 11`): `witness_hyps`
(since the internal notes cut of 2026-12-10 in the optional leaf `Erdos634.Draft.BeesonIsoT1211Wit`).
Uses H1 (`IrrPi alpha`), as the printed theorem does.
-/

namespace Erdos634.Draft.BeesonIsoT1211

open Erdos634.Geometry Erdos634.Draft.TheoremPConditional Erdos634.Draft.ISUMain

/-- Every prime `N`: no `N`-tiling of the isosceles triangle with base angles `alpha` (corners `0`, `1`) by the
tile `(alpha, pi/3 - alpha, 2 pi/3)`, `alpha` not in `Q pi` (H1). -/
theorem no_prime_tiling_twoPiThree {N : ℕ} (hN : N.Prime) (D : CongruentDissection N) {α a b c : ℝ}
    (hα : IrrPi α) (hm : D.model.TwoPiThreeData α a b c)
    (hA : D.target.angleAt 0 = α) (hB : D.target.angleAt 1 = α) : False := by
  refine thmIso_unrestricted_angles D hN hα hm ⟨0, 1, by decide, by rw [hA, hB]⟩ ?_
  intro hE
  have h0 := hE 0
  rw [hA] at h0
  exact hα ⟨1 / 3, by rw [h0]; push_cast; ring⟩

/-- Beeson Theorem 12.11: no `37`-tiling of an isosceles triangle with base angles `alpha` by a `gamma = 2 pi/3`
tile (H1: `alpha` not in `Q pi`). -/
theorem beeson_12_11 (D : CongruentDissection 37) {α a b c : ℝ}
    (hα : IrrPi α) (hm : D.model.TwoPiThreeData α a b c)
    (hA : D.target.angleAt 0 = α) (hB : D.target.angleAt 1 = α) : False :=
  no_prime_tiling_twoPiThree (by norm_num) D hα hm hA hB

-- internal notes cut (2026-12-10): the witness `witness_hyps` (2673-tiling) moved to `Erdos634.Draft.BeesonIsoT1211Wit`,
-- same namespace and name.

end Erdos634.Draft.BeesonIsoT1211

#print axioms Erdos634.Draft.BeesonIsoT1211.no_prime_tiling_twoPiThree
#print axioms Erdos634.Draft.BeesonIsoT1211.beeson_12_11
