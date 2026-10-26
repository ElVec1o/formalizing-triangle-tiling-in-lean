import Erdos634.Draft.L95CCevian

/-!
# L95C Cevian2: the single cevian cover with an extension point (audit batch 2026-10-26, G3(d))

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) 79-94), Beeson, Beeson-Zhang, Zhang, Roșu, Paliy, Herdt, Mihaletzky.
`SingleCover P A B w hD`: for any triangle `P A B` (counterclockwise) and `w > 0`, the triangle `P Y A` with `Y = A + w (A - B)` and `P A B` cover `P Y B` with disjoint interiors.
-/

namespace Erdos634.L95C.Cev

open Erdos634.Geometry Erdos634.CertCoord Erdos634.L95C.Gen

def SingleCover (P A B : P2) (w : ℝ) (hD : 0 < D3 P A B) : Prop :=
  ∃ (h1 : 0 < D3 P (ext_pt A B w) A) (h3 : 0 < D3 P (ext_pt A B w) B),
    (tri P (ext_pt A B w) A h1).carrier ∪ (tri P A B hD).carrier = (tri P (ext_pt A B w) B h3).carrier ∧
    Disjoint (interior (tri P (ext_pt A B w) A h1).carrier) (interior (tri P A B hD).carrier)

theorem single_cover (P A B : P2) (w : ℝ) (hD : 0 < D3 P A B) (hw : 0 < w) : SingleCover P A B w hD := by
  have h1 : 0 < D3 P (ext_pt A B w) A := by rw [D3_ext_tile]; exact mul_pos hw hD
  have h3 : 0 < D3 P (ext_pt A B w) B := by rw [D3_ext_whole]; exact mul_pos (by linarith) hD
  refine ⟨h1, h3, ?_⟩
  obtain ⟨_, e, d⟩ := cevian_split (P := P) (Q := ext_pt A B w) (R := B) (D := A) h1 hD (D3_ext_col A B w)
  exact ⟨e, d⟩

/-- The same cover for the extension point on the FAR side: `P B A` and `P A Y` (`Y = A + w (A - B)`) cover `P B Y`. -/
def SingleCoverFar (P A B : P2) (w : ℝ) (hD : 0 < D3 P B A) : Prop :=
  ∃ (h1 : 0 < D3 P A (ext_pt A B w)) (h3 : 0 < D3 P B (ext_pt A B w)),
    (tri P B A hD).carrier ∪ (tri P A (ext_pt A B w) h1).carrier = (tri P B (ext_pt A B w) h3).carrier ∧
    Disjoint (interior (tri P B A hD).carrier) (interior (tri P A (ext_pt A B w) h1).carrier)

theorem single_cover_far (P A B : P2) (w : ℝ) (hD : 0 < D3 P B A) (hw : 0 < w) : SingleCoverFar P A B w hD := by
  have h1 : 0 < D3 P A (ext_pt A B w) := by rw [D3_ext_far]; exact mul_pos hw hD
  have hc : D3 A B (ext_pt A B w) = 0 := by simp only [D3, det3, ext_pt]; ring
  have hsum : D3 P B (ext_pt A B w) = D3 P B A + D3 P A (ext_pt A B w) := by
    simp only [D3, det3, ext_pt]; ring
  have h3 : 0 < D3 P B (ext_pt A B w) := by rw [hsum]; linarith
  refine ⟨h1, h3, ?_⟩
  obtain ⟨_, e, d⟩ := cevian_split (P := P) (Q := B) (R := ext_pt A B w) (D := A) hD h1 hc
  exact ⟨e, d⟩

end Erdos634.L95C.Cev

#print axioms Erdos634.L95C.Cev.single_cover
