import Erdos634.Draft.L95CBoundSim
import Erdos634.Draft.L95CMirrorIso
import Erdos634.Draft.L95CFig3Gen
import Erdos634.Draft.L95CMirror

/-!
# L95C ClosingWrap: closing statement of Fig. 7 second picture WITH the target shape, plus supersession notes (audit batch 2026-10-26)

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) 79-94), Beeson, Beeson-Zhang, Zhang, Roșu, Paliy, Herdt, Mihaletzky.
The files below are NOT edited (rebuild cost); the corrections are recorded here.
* `L95CFig7SGen.fig7s_closing`: the docstring above the `R7_*` block was pasted from the first picture (it speaks of `A BL BR`, `BL M R2 BR`, equilateral target); for the SECOND picture the tiles are `ap L1 Z`, `ap Z R`, `B0 Zp R` and
  the trapezoid `B0 Zp Z L1`; the target is `B0 R ap` with squared sides `(b^2 (2a+b)^2, (a^2+ab+b^2)^2, a^2 (a+2b)^2)`.  The statement itself has no target-shape clause; `fig7s_closing_shape` adds it.
* `L95CMirror` (`lemma22ii_mirror`, `lemma22iii_mirror`): topological (cover + disjointness under arbitrary homeomorphisms), true of every tiling and with no consumer; its docstring claim "the same pieces" is
  only about the image sets.  SUPERSEDED by `L95CMirrorIso.lemma22ii_rat_iso`/`lemma22iii_rat_iso` (isometries, rational similar dissections).
* `L95CFig3Gen`: its title says "every alpha in (0, pi/4)"; the content is the hypothesis `hN : cos 2 alpha > 0` AND the chart/orientation hypotheses of the file, with `alpha >= pi/4` not covered (as its own header says).
  The restated, non-vacuous end statement is `L95CFig3All.fig3_all_alpha_tiling` (six hulls, SimTo for the four tile pieces and the target).
-/

namespace Erdos634.L95C.S7

open Erdos634.Geometry Erdos634.CertCoord Erdos634.L95C.Gen

theorem fig7s_closing_shape (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : b < a) :
    ∃ P : Par7, P.a = a ∧ P.b = b ∧
      ((⋃ i, (S7_tl P i).carrier) = (S7_T P).carrier ∧
        Pairwise fun i j => Disjoint (interior (S7_tl P i).carrier) (interior (S7_tl P j).carrier)) ∧
      SimTo (a ^ 2) (b ^ 2) (a ^ 2 + a * b + b ^ 2) (S7_ap P) (S7_L1 P) (S7_Z P) ∧
      SimTo (a ^ 2) (b ^ 2) (a ^ 2 + a * b + b ^ 2) (S7_ap P) (S7_R P) (S7_Z P) ∧
      SimTo (a ^ 2) (b ^ 2) (a ^ 2 + a * b + b ^ 2) (S7_R P) (S7_B0 P) (S7_Zp P) ∧
      SimTo (b ^ 2 * (2 * a + b) ^ 2) ((a ^ 2 + a * b + b ^ 2) ^ 2) (a ^ 2 * (a + 2 * b) ^ 2) (S7_B0 P) (S7_R P) (S7_ap P) := by
  obtain ⟨P, h1, h2, ht, s1, s2, s3, -⟩ := fig7s_closing a b ha hb hab
  refine ⟨P, h1, h2, ht, s1, s2, s3, ?_⟩
  have := fig7s_target_shape P
  rw [h1, h2] at this
  exact this

end Erdos634.L95C.S7

#print axioms Erdos634.L95C.S7.fig7s_closing_shape
