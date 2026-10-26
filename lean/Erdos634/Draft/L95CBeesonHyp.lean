import Mathlib

/-!
# L95C BeesonHyp: Beeson's printed hypothesis of Theorem 24 versus the Lean hypothesis of `ratsim_iso_beeson` (Stage A-fix6, 2026-10-26)

NOTE / UNAUDITED.  Credit: Beeson (arXiv 1206.2229v4, Thm 24, p. 4044 of the text file), Laczkovich, Beeson-Zhang, Zhang.
Printed (Beeson Thm 24): tile `(a, b, c)` with angles `(alpha, beta, gamma)`, `3 alpha + 2 beta = pi`, integers without common factor (so `c | a^2`), and
`a^2 c < b (a^2 + b^2)`; conclusion: for some `N`, some isosceles triangle with base angles `alpha + beta` can be `N`-tiled by the tile.
Lean (`LaczFormalL28Beeson.ratsim_iso_beeson`): `b c = c^2 - a^2` (this IS `3 alpha + 2 beta = pi`, Beeson's Lemma 52 relation), hypothesis `a^4 < b^3 c`, and every isosceles `T'` with
apex angle `alpha` and rational legs is a rational similar dissection (`RatSimDiss`).  Here: under `b c = c^2 - a^2`, `c > 0`, the two hypotheses are EQUIVALENT
(`a^2 (c - b) = a^4 / c`).  The Lean conclusion (every rational-leg isosceles triangle with apex `alpha`, unscaled) implies the printed existential one (`RatSimDiss` + Lemma 2.1 gives a congruent tiling);
the integrality "no common factor" is not needed (rational tiles; scaling).
-/

namespace Erdos634.L95C

theorem beeson_hyp_iff (a b c : ℝ) (hc : 0 < c) (hrel : b * c = c ^ 2 - a ^ 2) :
    a ^ 2 * c < b * (a ^ 2 + b ^ 2) ↔ a ^ 4 < b ^ 3 * c := by
  have key : a ^ 2 * c - b * (a ^ 2 + b ^ 2) = (a ^ 4 - b ^ 3 * c) / c := by
    field_simp
    have : a ^ 2 = c ^ 2 - b * c := by linarith
    rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, this]
    ring
  constructor
  · intro h
    have : (a ^ 4 - b ^ 3 * c) / c < 0 := by rw [← key]; linarith
    have := (div_neg_iff.mp this)
    rcases this with ⟨_, h2⟩ | ⟨h1, h2⟩
    · linarith
    · linarith
  · intro h
    have : (a ^ 4 - b ^ 3 * c) / c < 0 := div_neg_of_neg_of_pos (by linarith) hc
    linarith

end Erdos634.L95C
#print axioms Erdos634.L95C.beeson_hyp_iff
