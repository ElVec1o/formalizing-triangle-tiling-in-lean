import Erdos634.Draft.BeesonRF20K
import Erdos634.Draft.ApexWitness44

/-!
# Beeson 1206.2229 v4, Lemmas 15/16: witnesses for the angle hypotheses on the REAL 44-tiling (chunk W)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Lemmas 15, 16), Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

The kernel-checked 44-tiling `D44` (tile `(2,3,4)` scaled by 8; `Tiling44Bridge`) is a `CongruentDissection` with `3 alpha + 2 beta = pi`, `alpha/pi` irrational (model vertices `0, 1, 2` carry
`alpha, beta, gamma`).  So the angle hypotheses `hperm`, `hrel`, `hirr` of chunks A-K are satisfied by a real tiling, and the lemmas of chunk A/E/F that need only them are instantiated:
`D44_angles_inj`, `D44_sd_ne`, `D44_gamma_gt_half`.

WHAT CANNOT BE WITNESSED, AND WHY.  Printed Lemma 15/16 are lemmas of the reductio proof of printed Theorem 2: they assume (besides `3 alpha + 2 beta = pi`, `alpha/pi` irrational, `ABC` not similar
to the tile) that the tiling witnesses NO `a`-relation (`NoRelation D`, resp. the unrelated labelling `a = sideLen D 2`).  Printed Theorem 2 says that every such tiling DOES witness an `a`-relation.
So the full hypothesis set of `link_next_a`, `lemma15_degrees_a`, `tail_no_mismatch`, `lemma16_pattern` is unsatisfiable by any real tiling if printed Theorem 2 is true (it is only claimed for these
lemmas, as in the print, that the conclusions follow from the hypotheses).  Each hypothesis is witnessed separately: the angle block here; `NoRelation` on any tile without a relation
(e.g. a single scalene tile, but then the angle block fails); the link / arrow data need a tiling with a `Gamma_a` link, which by Lemma 15 propagates forever and, finitely, cannot exist without
an `a`-relation.  The corpus tilings 143, 99, 77, 63 all have a tile with an angle that is a rational multiple of `pi` (`2 pi / 3` for 143), which `hirr` together with `3 alpha + 2 beta = pi` excludes
(if one angle is a rational multiple of `pi` then all three are).
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.Z15Real Erdos634.Draft.ApexWitness44

namespace Erdos634.Draft.BeesonRF20

theorem D44_hrel_irr :
    3 * mA D44 0 + 2 * mA D44 1 = Real.pi ∧ ¬ ∃ q : ℚ, mA D44 0 = (q : ℝ) * Real.pi := by
  have hα : mA D44 0 = Erdos634.BaseBetaTargetCoord.modelAlpha 1 ((2 : ℕ) : ℝ) := D44_hα
  have hβ : mA D44 1 = Erdos634.BaseBetaTargetCoord.modelBeta 1 ((2 : ℕ) : ℝ) := D44_hβ
  have hA := D44_angleData
  refine ⟨?_, ?_⟩
  · rw [hα, hβ]; exact hA.hrel
  · rw [hα]; exact hA.hirr

theorem D44_hrel' : 3 * mA D44 0 + 2 * mA D44 (0 + 1) = Real.pi ∨ 3 * mA D44 0 + 2 * mA D44 (0 + 2) = Real.pi :=
  Or.inl D44_hrel_irr.1

theorem D44_angles_inj : ∀ i j : Fin 3, mA D44 i = mA D44 j → i = j :=
  angles_inj D44 0 D44_hrel' D44_hrel_irr.2

theorem D44_sd_ne : sd D44 (0 + 1) ≠ sd D44 0 ∧ sd D44 (0 + 2) ≠ sd D44 0 := sd_ne D44 0 D44_angles_inj

theorem D44_gamma_gt_half : Real.pi / 2 < mA D44 2 :=
  gamma_gt_half D44 0 1 2 (Or.inl ⟨rfl, rfl⟩) D44_hrel_irr.1

theorem D44_even_nonA (x y z : ℕ)
    (h : (x : ℝ) * mA D44 (0 + 1) + y * mA D44 (0 + 2) + z * mA D44 0 = Real.pi) : Even (x + y) :=
  even_nonA D44 0 D44_hrel' D44_hrel_irr.2 x y z h

end Erdos634.Draft.BeesonRF20

#print axioms Erdos634.Draft.BeesonRF20.D44_hrel_irr
#print axioms Erdos634.Draft.BeesonRF20.D44_angles_inj
#print axioms Erdos634.Draft.BeesonRF20.D44_sd_ne
#print axioms Erdos634.Draft.BeesonRF20.D44_gamma_gt_half
#print axioms Erdos634.Draft.BeesonRF20.D44_even_nonA
