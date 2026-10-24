import Mathlib
import Erdos634.Draft.BeesonMap36h

/-!
# Beeson 1206.1974 v7, Lemma 7.5 (i) / BM-L75: the rational instance `(alpha, beta) = (3 pi / 10, pi / 5)`

NOTE, UNAUDITED.  2026-10-24.  Credit: Michael Beeson (1206.1974 v7 Lemma 4.3, Lemma 7.4, Thm 7.6, Thm 7.8), Beeson-Rosu, Zhang,
Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

WHAT THE PRINT DOES.  Thm 7.8 never runs a rational `alpha` through Lemma 7.5.  It sends it to Thm 7.6, whose proof splits on Lemma 7.4:
(a) `a, b in Q(lam)`: Lemma 4.3 leaves `alpha, beta in {pi/3, pi/4, pi/6}`; (b) `D = 0`: `AB` is made of `a` edges, `a = lam / p`, and the
print argues `2 alpha = m beta`, `m = 3` gives `(3 pi/10, pi/5)` and kills it by Lemma 7.2 ("since alpha is an odd multiple of beta").
That last step is WRONG for this instance (`alpha = (3/2) beta`; five tiles of angle `pi/5` fill a straight angle, so the parity step of
Lemma 7.1 fails and the Gamma_c link need not continue); see NOTES.md round 8.  The correct kill is a pure ARITHMETIC argument:
`a = lam / p` gives `a^2 in Q`, while `sin^2 (pi/5)`, `cos^2 (pi/5)` are irrational (via Niven on `cos 2 alpha`).  That argument is
already in the corpus as `BeesonMap36.half_cases` inside `rat_branch_angles` (any rational `alpha`, real `CongruentDissection`, reflections
allowed); this file only specialises it to the instance and states the exclusion explicitly.

`instance_N_twice_square`: tile `(3 pi/10, pi/5, pi/2)`, target `(pi/5, pi/5, 3 pi/5)`  =>  `N = 2 k^2`.
`instance_irr_excluded`: ... and `N` not twice a square (`lam = sqrt(N/2)` irrational)  =>  `False`.
`rational_alpha_irr`: any rational `alpha` with `N` not twice a square forces `alpha in {pi/3, pi/4, pi/6}`.
No tiling is excluded when `N = 2 k^2` (the altitude of the (36,36,108) triangle splits it into two tiles: N = 2).
-/

open scoped Classical

namespace Erdos634.Draft.BeesonL87

open Erdos634.Geometry Erdos634.BeesonMap36 Erdos634.Draft.TheoremPConditional Erdos634.Draft.LaczFormal

theorem rational_alpha_irr {N : ℕ} (D : CongruentDissection N) {α β : ℝ} (ht : TileAngles D α β (Real.pi / 2))
    (hg : TgtAngles D β β (2 * α)) (hq : ∃ q : ℚ, α = q * Real.pi) (hN : ¬ ∃ k : ℕ, N = 2 * k ^ 2) :
    α = Real.pi / 4 ∨ α = Real.pi / 3 ∨ α = Real.pi / 6 := by
  rcases rat_branch_angles D ht hg hq with h | ⟨-, h, -⟩ | ⟨k, -, h, -⟩ | ⟨k, -, h, -⟩
  · exact absurd h hN
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem instance_N_twice_square {N : ℕ} (D : CongruentDissection N)
    (ht : TileAngles D (3 * Real.pi / 10) (Real.pi / 5) (Real.pi / 2))
    (hg : TgtAngles D (Real.pi / 5) (Real.pi / 5) (2 * (3 * Real.pi / 10))) : ∃ k : ℕ, N = 2 * k ^ 2 := by
  by_contra hN
  have hpi := Real.pi_pos
  have hq : ∃ q : ℚ, 3 * Real.pi / 10 = q * Real.pi := ⟨3 / 10, by push_cast; ring⟩
  rcases rational_alpha_irr D ht hg hq hN with h | h | h <;> linarith

theorem instance_irr_excluded {N : ℕ} (D : CongruentDissection N)
    (ht : TileAngles D (3 * Real.pi / 10) (Real.pi / 5) (Real.pi / 2))
    (hg : TgtAngles D (Real.pi / 5) (Real.pi / 5) (2 * (3 * Real.pi / 10)))
    (hN : ¬ ∃ k : ℕ, N = 2 * k ^ 2) : False := by
  obtain ⟨k, hk⟩ := instance_N_twice_square D ht hg
  exact hN ⟨k, hk⟩

end Erdos634.Draft.BeesonL87

#print axioms Erdos634.Draft.BeesonL87.rational_alpha_irr
#print axioms Erdos634.Draft.BeesonL87.instance_N_twice_square
#print axioms Erdos634.Draft.BeesonL87.instance_irr_excluded
