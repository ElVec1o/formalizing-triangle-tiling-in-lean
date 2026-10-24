import Erdos634.Draft.LaczDM140T53VB

/-!
# Laczkovich 1995 Thm 5.3 verbatim, with FINITENESS exposed (closes gap G1 of the 2026-10-25 audit)

NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 5.3), Beeson-Zhang, Beeson-Rosu.
`sT`, `cT` are `Set.ncard`, which is `0` on infinite sets.  `thm53_verbatim_fin` adds that the counted sets `sSet T`, `cSet T`
are `Set.Finite` (already proved in the chain, `T53d.thm53_full_any`), so the printed numbers s(T), c(T) are genuine.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.Draft.TheoremPConditional Erdos634.Draft.LaczFormal Erdos634.Laczkovich9

namespace Erdos634.Laczkovich9

theorem thm53_verbatim_fin (T : Tri) (hrat : RatAngles T) (hneq : ¬ EquilSides T) :
    (Erdos634.Draft.LaczFormal.T51i14.sSet T).Finite ∧ (cSet T).Finite ∧
    Erdos634.Draft.LaczFormal.T51i14.sT T ≤ 4 ∧ cT T ≤ 2 ∧
    ((¬ IsoSides T ∨ (IsoSides T ∧ RightTri T)) → cT T = 1) ∧
    ((IsoSides T ∧ ¬ RightTri T) → cT T = 2) := by
  have hne : ∃ k, T.angleAt k ≠ Real.pi / 3 := by
    by_contra hc
    push_neg at hc
    exact hneq ((equilSides_iff_angles T).mpr hc)
  obtain ⟨hs, -, hc, -⟩ := thm53_full_any T (commAngles_of_rat T hrat) hne
  exact ⟨hs, hc, thm53_verbatim T hrat hneq⟩

/-- `wit_c2` re-run through the finite form. -/
theorem wit_c2_fin :
    (RatAngles (witTri 0) ∧ ¬ EquilSides (witTri 0) ∧ IsoSides (witTri 0) ∧ ¬ RightTri (witTri 0)) ∧
    (cSet (witTri 0)).Finite ∧ cT (witTri 0) = 2 := by
  obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := wit_c2
  obtain ⟨-, hf, -, -, -, h⟩ := thm53_verbatim_fin _ h1 h2
  exact ⟨⟨h1, h2, h3, h4⟩, hf, h ⟨h3, h4⟩⟩

theorem wit_right_iso_fin :
    (RatAngles RI ∧ ¬ EquilSides RI ∧ IsoSides RI ∧ RightTri RI) ∧
    (cSet RI).Finite ∧ cT RI = 1 := by
  obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := wit_right_iso
  obtain ⟨-, hf, -, -, h, -⟩ := thm53_verbatim_fin _ h1 h2
  exact ⟨⟨h1, h2, h3, h4⟩, hf, h (Or.inr ⟨h3, h4⟩)⟩

theorem wit_scalene_fin :
    (RatAngles SC ∧ ¬ EquilSides SC ∧ ¬ IsoSides SC) ∧
    (cSet SC).Finite ∧ cT SC = 1 := by
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := wit_scalene
  obtain ⟨-, hf, -, -, h, -⟩ := thm53_verbatim_fin _ h1 h2
  exact ⟨⟨h1, h2, h3⟩, hf, h (Or.inl h3)⟩

end Erdos634.Laczkovich9

#print axioms Erdos634.Laczkovich9.thm53_verbatim_fin
#print axioms Erdos634.Laczkovich9.wit_c2_fin
#print axioms Erdos634.Laczkovich9.wit_right_iso_fin
#print axioms Erdos634.Laczkovich9.wit_scalene_fin
