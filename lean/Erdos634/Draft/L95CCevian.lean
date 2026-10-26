import Erdos634.Draft.L95CGenKit

/-!
# L95C Cevian: the generic cevian cut of a triangle, over the reals (audit batch 2026-10-26, G3(d))

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) 79-94), Beeson, Beeson-Zhang, Zhang, Roșu, Paliy, Herdt, Mihaletzky.
`cevian_split`: if `D` is a point of the segment `Q R` (`D3 D Q R = 0`) strictly inside it (both sub-triangles positively oriented), then the triangles `P Q D` and `P D R` cover `P Q R` and have disjoint interiors.
Only determinants enter, so the statement holds for every triangle (for every angle): this is the reason the cevian-cut pictures of Laczkovich's Figs. 5 and 7 close whenever the inner pieces do.
`ext_pt A B w = A + w (A - B)` is the point of the line `B A` beyond `A`, at distance `w |A B|`; the `D3` identities below are generic algebra.
-/

namespace Erdos634.L95C.Cev

open Erdos634.Geometry Erdos634.CertCoord Erdos634.L95C.Gen

theorem cevian_split {P Q R D : P2} (h1 : 0 < D3 P Q D) (h2 : 0 < D3 P D R) (hc : D3 D Q R = 0) :
    ∃ h : 0 < D3 P Q R,
      (tri P Q D h1).carrier ∪ (tri P D R h2).carrier = (tri P Q R h).carrier ∧
      Disjoint (interior (tri P Q D h1).carrier) (interior (tri P D R h2).carrier) := by
  have hsum : D3 P Q R = D3 P Q D + D3 P D R + D3 D Q R := by simp only [D3, det3]; ring
  have h : 0 < D3 P Q R := by rw [hsum, hc]; linarith
  refine ⟨h, ?_, quad_tris_disj h1 h2⟩
  have hC : 0 ≤ D3 Q D R := by
    have : D3 Q D R = - D3 D Q R := by simp only [D3, det3]; ring
    rw [this, hc]; norm_num
  have hq := hull_quad_eq h1 h2 h.le hC
  rw [← hq, carrier_tri P Q R h]
  apply Set.Subset.antisymm
  · apply convexHull_min _ (convex_convexHull ℝ _)
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact subset_convexHull ℝ _ (by simp)
    · exact subset_convexHull ℝ _ (by simp)
    · have := pt_mem_tri h (x := D) ⟨hc.ge, h2.le, h1.le⟩
      rwa [carrier_tri P Q R h] at this
    · exact subset_convexHull ℝ _ (by simp)
  · apply convexHull_mono
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    rcases hx with rfl | rfl | rfl <;> simp

/-- The point `A + w (A - B)` beyond `A` on the ray `B A`. -/
def ext_pt (A B : P2) (w : ℝ) : P2 := (A.1 + w * (A.1 - B.1), A.2 + w * (A.2 - B.2))

theorem D3_ext_tile (P A B : P2) (w : ℝ) : D3 P (ext_pt A B w) A = w * D3 P A B := by
  simp only [D3, det3, ext_pt]; ring

theorem D3_ext_whole (P A B : P2) (w : ℝ) : D3 P (ext_pt A B w) B = (1 + w) * D3 P A B := by
  simp only [D3, det3, ext_pt]; ring

theorem D3_ext_col (A B : P2) (w : ℝ) : D3 A (ext_pt A B w) B = 0 := by
  simp only [D3, det3, ext_pt]; ring

theorem D3_ext_far (P A B : P2) (w : ℝ) : D3 P A (ext_pt A B w) = w * D3 P B A := by
  simp only [D3, det3, ext_pt]; ring

theorem D3_cyc (P Q R : P2) : D3 Q R P = D3 P Q R := by simp only [D3, det3]; ring

theorem carrier_tri_cyc (P Q R : P2) (h : 0 < D3 P Q R) (h' : 0 < D3 Q R P) :
    (tri Q R P h').carrier = (tri P Q R h).carrier := by
  rw [carrier_tri, carrier_tri]
  congr 1
  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

theorem dsq_pos_of_D3 {A Y Z : P2} (h : D3 A Y Z ≠ 0) : 0 < dsq Y Z := by
  by_contra hc
  have h0 : dsq Y Z = 0 := le_antisymm (not_lt.mp hc) (by unfold dsq; positivity)
  have h1 : Y.1 - Z.1 = 0 := by unfold dsq at h0; nlinarith [sq_nonneg (Y.1 - Z.1), sq_nonneg (Y.2 - Z.2)]
  have h2 : Y.2 - Z.2 = 0 := by unfold dsq at h0; nlinarith [sq_nonneg (Y.1 - Z.1), sq_nonneg (Y.2 - Z.2)]
  apply h
  have e1 : Y.1 = Z.1 := by linarith
  have e2 : Y.2 = Z.2 := by linarith
  simp only [D3, det3, e1, e2]; ring

/-- The three cevian covers of the pictures built on a triangle `P BR BL` (apex `P`, base `BR BL`): `B` beyond `BR`, `C` beyond `BL`, `X` beyond `BL` on the ray `P BL`.
(1) `P B BR` + `P BR BL` = `P B BL`;  (2) `P B BL` + `P BL C` = `P B C`;  (3) `B X BL` + `P B BL` = `B X P`. -/
def PicsCover (P BR BL : P2) (w μ : ℝ) (hD : 0 < D3 P BR BL) : Prop :=
    ∃ (h1 : 0 < D3 P (ext_pt BR BL w) BR) (h3 : 0 < D3 P (ext_pt BR BL w) BL)
      (h4 : 0 < D3 P BL (ext_pt BL BR w)) (h5 : 0 < D3 P (ext_pt BR BL w) (ext_pt BL BR w))
      (h6 : 0 < D3 (ext_pt BR BL w) (ext_pt BL P μ) BL) (h8 : 0 < D3 (ext_pt BR BL w) (ext_pt BL P μ) P),
      ((tri P (ext_pt BR BL w) BR h1).carrier ∪ (tri P BR BL hD).carrier = (tri P (ext_pt BR BL w) BL h3).carrier ∧
        Disjoint (interior (tri P (ext_pt BR BL w) BR h1).carrier) (interior (tri P BR BL hD).carrier)) ∧
      ((tri P (ext_pt BR BL w) BL h3).carrier ∪ (tri P BL (ext_pt BL BR w) h4).carrier = (tri P (ext_pt BR BL w) (ext_pt BL BR w) h5).carrier ∧
        Disjoint (interior (tri P (ext_pt BR BL w) BL h3).carrier) (interior (tri P BL (ext_pt BL BR w) h4).carrier)) ∧
      ((tri (ext_pt BR BL w) (ext_pt BL P μ) BL h6).carrier ∪ (tri P (ext_pt BR BL w) BL h3).carrier =
          (tri (ext_pt BR BL w) (ext_pt BL P μ) P h8).carrier ∧
        Disjoint (interior (tri (ext_pt BR BL w) (ext_pt BL P μ) BL h6).carrier) (interior (tri P (ext_pt BR BL w) BL h3).carrier)) 

theorem pics_cover (P BR BL : P2) (w μ : ℝ) (hD : 0 < D3 P BR BL) (hw : 0 < w) (hμ : 0 < μ) :
    PicsCover P BR BL w μ hD := by
  unfold PicsCover
  have h1 : 0 < D3 P (ext_pt BR BL w) BR := by rw [D3_ext_tile]; exact mul_pos hw hD
  have h3 : 0 < D3 P (ext_pt BR BL w) BL := by rw [D3_ext_whole]; exact mul_pos (by linarith) hD
  have h4 : 0 < D3 P BL (ext_pt BL BR w) := by
    have : D3 P BL (ext_pt BL BR w) = w * D3 P BR BL := by simp only [D3, det3, ext_pt]; ring
    rw [this]; exact mul_pos hw hD
  have h5 : 0 < D3 P (ext_pt BR BL w) (ext_pt BL BR w) := by
    have : D3 P (ext_pt BR BL w) (ext_pt BL BR w) = D3 P (ext_pt BR BL w) BL + D3 P BL (ext_pt BL BR w) := by
      simp only [D3, det3, ext_pt]; ring
    rw [this]; linarith
  have h6 : 0 < D3 (ext_pt BR BL w) (ext_pt BL P μ) BL := by
    have : D3 (ext_pt BR BL w) (ext_pt BL P μ) BL = μ * D3 P (ext_pt BR BL w) BL := by
      simp only [D3, det3, ext_pt]; ring
    rw [this]; exact mul_pos hμ h3
  have h7 : 0 < D3 (ext_pt BR BL w) BL P := by
    have := D3_cyc P (ext_pt BR BL w) BL; linarith
  have h8 : 0 < D3 (ext_pt BR BL w) (ext_pt BL P μ) P := by
    have : D3 (ext_pt BR BL w) (ext_pt BL P μ) P = D3 (ext_pt BR BL w) (ext_pt BL P μ) BL + D3 (ext_pt BR BL w) BL P := by
      simp only [D3, det3, ext_pt]; ring
    rw [this]; linarith
  refine ⟨h1, h3, h4, h5, h6, h8, ?_, ?_, ?_⟩
  · obtain ⟨_, e, d⟩ := cevian_split (P := P) (Q := ext_pt BR BL w) (R := BL) (D := BR) h1 hD (D3_ext_col BR BL w)
    exact ⟨e, d⟩
  · have hc : D3 BL (ext_pt BR BL w) (ext_pt BL BR w) = 0 := by simp only [D3, det3, ext_pt]; ring
    obtain ⟨_, e, d⟩ := cevian_split (P := P) (Q := ext_pt BR BL w) (R := ext_pt BL BR w) (D := BL) h3 h4 hc
    exact ⟨e, d⟩
  · have hc : D3 BL (ext_pt BL P μ) P = 0 := by simp only [D3, det3, ext_pt]; ring
    obtain ⟨_, e, d⟩ := cevian_split (P := ext_pt BR BL w) (Q := ext_pt BL P μ) (R := P) (D := BL) h6 h7 hc
    have hcyc := carrier_tri_cyc P (ext_pt BR BL w) BL h3 h7
    rw [hcyc] at e d
    exact ⟨e, d⟩

end Erdos634.L95C.Cev

#print axioms Erdos634.L95C.Cev.pics_cover
