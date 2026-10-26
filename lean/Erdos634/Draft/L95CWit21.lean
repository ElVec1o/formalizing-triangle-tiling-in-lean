import Erdos634.Draft.LaczFormalL21
import Erdos634.Draft.LaczFormalL22Par

/-!
# L95C Wit21: a witness for ALL hypotheses of Laczkovich DM 140 (1995), Lemma 2.1 (Stage A, 2026-10-26)

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Lemma 2.1), Beeson, Beeson-Zhang, Zhang, Roșu, Paliy, Herdt.
Formalization debt, not /goal progress.  The existing `lemma21_nat_witness` is for `lemma21_nat` with an arbitrary `Δ` (the hypothesis
`IsRationalTri Δ` is not exhibited).  Here `lemma21` itself is applied to a genuinely rational tile `R : RTri` (any), the region being the
single triangle `2 Δ` (one tile, ratio `ρ = 2`, rational, similar to `Δ`), so that every hypothesis of `lemma21` is discharged.
-/

open Erdos634 Erdos634.Geometry Erdos634.LaczL22 Erdos634.Realizable

namespace Erdos634.L95C

theorem l95c_lemma21_instance (R : RTri) :
    ∃ (q : ℕ) (hq : 0 < q) (M : ℕ) (C : RegionDissection.CongruentRegionDissection M),
      C.region = (LaczL21.witnessRegion R.Δ).region ∧
      C.model = scaleTri (1 / (q : ℝ)) (one_div_pos.mpr (Nat.cast_pos.mpr hq)).ne' R.Δ := by
  refine LaczL21.lemma21 R.Δ R.rational (LaczL21.witnessRegion R.Δ) (fun _ => 2) (fun _ => by norm_num) ?_ ?_
  · intro i j k
    obtain ⟨s, hs⟩ := R.rational j k
    refine ⟨2 * s, ?_⟩
    show dist ((scaleTri (2 : ℝ) (by norm_num) R.Δ).pts j) ((scaleTri (2 : ℝ) (by norm_num) R.Δ).pts k) = _
    simp only [scaleTri_pts]
    rw [Erdos634.Realizable.dist_homothety, abs_of_pos (by norm_num : (0 : ℝ) < 2), hs]
    push_cast; ring
  · intro i
    exact Tri.Congruent.refl _

end Erdos634.L95C

#print axioms Erdos634.L95C.l95c_lemma21_instance
