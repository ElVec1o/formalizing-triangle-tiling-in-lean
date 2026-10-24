-- Draft/LaczFormalDCG19Ear99Hex.lean -- REGION IDENTIFICATION (part 2): `loopRegion hexLoop` equals the explicit L-shaped set
--   {0<=x<=2, 0<=y<=1} union {0<=x<=1, 1<=y<=2}.  Route: diagonal split (0,0)-(1,1) (`diag_region_eq`) into two quadrilaterals, one ear cut each (`ear_region_eq`),
--   triangles via `tri_region`; then linear arithmetic.  Restates the Lhexagon bound with the explicit set.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear99

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection
open Erdos634.Draft.LaczFormal4
open Fin.NatCast
open Erdos634.Draft.LaczFormal.WN (windP wind turnSum angStep edgeSetP)
open Erdos634.CertCoord (mkPt mkPt_zero mkPt_one)

namespace Erdos634.Draft.LaczFormal4E

/-- Region of a convex-style quadrilateral a,b,c,d (counter-clockwise, `a` leftmost, ear at `a`): union of two closed triangles. -/
theorem quad_region (Q : SimpleLoop (1 + 3)) (a b c d : Plane)
    (v0 : Q.v 0 = a) (v1 : Q.v 1 = b) (v2 : Q.v 2 = c) (v3 : Q.v 3 = d)
    (hA : 0 < oriP d a b) (hB : 0 < oriP d b c) (hb : a 0 ≤ b 0) (hc : a 0 ≤ c 0) (hd : a 0 ≤ d 0)
    (hE : OutTri d a b c) : loopRegion Q = closedTri d a b ∪ closedTri d b c := by
  have w0 : VNL Q 0 = a := by simpa [VNL] using v0
  have w1 : VNL Q 1 = b := by simpa [VNL] using v1
  have w2 : VNL Q 2 = c := by simpa [VNL] using v2
  have w3 : VNL Q (1 + 2) = d := by simpa [VNL] using v3
  have hA' : 0 < oriP (VNL Q (1 + 2)) (VNL Q 0) (VNL Q 1) := by rw [w3, w0, w1]; exact hA
  have hleft : ∀ i : Fin (1 + 3), (VNL Q 0) 0 ≤ (Q.v i) 0 := by
    intro i
    rw [w0]
    fin_cases i
    · show a 0 ≤ (Q.v 0) 0; rw [v0]
    · show a 0 ≤ (Q.v 1) 0; rw [v1]; exact hb
    · show a 0 ≤ (Q.v 2) 0; rw [v2]; exact hc
    · show a 0 ≤ (Q.v 3) 0; rw [v3]; exact hd
  have hempty : ∀ t : ℕ, 2 ≤ t → t ≤ 1 + 1 → OutTri (VNL Q (1 + 2)) (VNL Q 0) (VNL Q 1) (VNL Q t) := by
    intro t h1 h2
    have : t = 2 := by omega
    subst this
    rw [w3, w0, w1, w2]; exact hE
  obtain ⟨heq, -⟩ := ear_region_eq Q (le_refl 1) hA' hleft hempty
  rw [heq, w3, w0, w1]
  rw [Set.union_comm]
  congr 1
  refine tri_region _ d b c ?_ ?_ ?_ hB <;> simp [cutLoop, v1, v2, v3]

theorem hv0 : VNL hexLoop 0 = mkPt 0 0 := rfl
theorem hv1 : VNL hexLoop 1 = mkPt 2 0 := rfl
theorem hv2 : VNL hexLoop 2 = mkPt 2 1 := rfl
theorem hv3 : VNL hexLoop 3 = mkPt 1 1 := rfl
theorem hv4 : VNL hexLoop 4 = mkPt 1 2 := rfl
theorem hv5 : VNL hexLoop 5 = mkPt 0 2 := rfl


/-- The explicit L-shaped hexagon region. -/
def hexSet : Set Plane := {x | (0 ≤ x 0 ∧ x 0 ≤ 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1) ∨ (0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 1 ≤ x 1 ∧ x 1 ≤ 2)}

theorem splitHyp_hex : SplitHyp hexLoop 3 where
  hm := by norm_num
  hA := by
    show 0 < oriP (VNL hexLoop 5) (VNL hexLoop 0) (VNL hexLoop 1)
    rw [hv5, hv0, hv1]; unfold oriP; norm_num [mkPt_zero, mkPt_one]
  ht1 := by norm_num
  ht2 := by norm_num
  hxT := by
    show ¬ OutTri (VNL hexLoop 5) (VNL hexLoop 0) (VNL hexLoop 1) (VNL hexLoop 3)
    rw [hv5, hv0, hv1, hv3]; unfold OutTri oriP; norm_num [mkPt_zero, mkPt_one]
  hmax := by
    intro s h1 h2
    have h2' : s ≤ 4 := h2
    interval_cases s
    · left; show OutTri (VNL hexLoop 5) (VNL hexLoop 0) (VNL hexLoop 1) (VNL hexLoop 2)
      rw [hv5, hv0, hv1, hv2]; unfold OutTri oriP; norm_num [mkPt_zero, mkPt_one]
    · right; exact le_refl _
    · left; show OutTri (VNL hexLoop 5) (VNL hexLoop 0) (VNL hexLoop 1) (VNL hexLoop 4)
      rw [hv5, hv0, hv1, hv4]; unfold OutTri oriP; norm_num [mkPt_zero, mkPt_one]

theorem loopRegion_hexLoop : loopRegion hexLoop = hexSet := by
  have hlex : ∀ j : ℕ, j < 3 + 3 → (VNL hexLoop 0) 0 < (VNL hexLoop j) 0 ∨ ((VNL hexLoop 0) 0 = (VNL hexLoop j) 0 ∧ (VNL hexLoop 0) 1 ≤ (VNL hexLoop j) 1) := by
    intro j hj
    have : j < 6 := hj
    interval_cases j
    · right; rw [hv0]; exact ⟨rfl, le_refl _⟩
    · left; rw [hv0, hv1]; norm_num [mkPt_zero, mkPt_one]
    · left; rw [hv0, hv2]; norm_num [mkPt_zero, mkPt_one]
    · left; rw [hv0, hv3]; norm_num [mkPt_zero, mkPt_one]
    · left; rw [hv0, hv4]; norm_num [mkPt_zero, mkPt_one]
    · right; rw [hv0, hv5]; norm_num [mkPt_zero, mkPt_one]
  obtain ⟨heq, -⟩ := diag_region_eq splitHyp_hex 3 rfl hlex
  rw [heq]
  have e1 : loopRegion (P1 splitHyp_hex) = closedTri (mkPt 1 1) (mkPt 0 0) (mkPt 2 0) ∪ closedTri (mkPt 1 1) (mkPt 2 0) (mkPt 2 1) := by
    refine quad_region _ (mkPt 0 0) (mkPt 2 0) (mkPt 2 1) (mkPt 1 1) rfl rfl rfl rfl ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first
      | (unfold oriP; norm_num [mkPt_zero, mkPt_one]; done)
      | (unfold OutTri oriP; norm_num [mkPt_zero, mkPt_one]; done)
      | (simp [mkPt_zero, mkPt_one])
  have e2 : loopRegion (P2 splitHyp_hex 3 rfl) = closedTri (mkPt 0 2) (mkPt 0 0) (mkPt 1 1) ∪ closedTri (mkPt 0 2) (mkPt 1 1) (mkPt 1 2) := by
    rw [← loopRegion_rot _ (3 : Fin 4)]
    refine quad_region _ (mkPt 0 0) (mkPt 1 1) (mkPt 1 2) (mkPt 0 2) rfl rfl rfl rfl ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first
      | (unfold oriP; norm_num [mkPt_zero, mkPt_one]; done)
      | (unfold OutTri oriP; norm_num [mkPt_zero, mkPt_one]; done)
      | (simp [mkPt_zero, mkPt_one])
  rw [e1, e2]
  ext x
  simp only [Set.mem_union, closedTri, hexSet, Set.mem_setOf_eq, oriP, mkPt_zero, mkPt_one]
  constructor
  · rintro (((⟨a, b, c⟩ | ⟨a, b, c⟩) | (⟨a, b, c⟩ | ⟨a, b, c⟩)))
    all_goals
      rcases le_or_gt (x 1) 1 with hy | hy
      · left; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
      · right; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · intro h
    rcases h with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ <;>
    rcases le_total (x 1) (x 0) with h1 | h1 <;> rcases le_total (x 0 + x 1) 2 with h2 | h2 <;> rcases le_total (x 0) 1 with h3 | h3 <;>
    first
      | exact Or.inl (Or.inl ⟨by linarith, by linarith, by linarith⟩)
      | exact Or.inl (Or.inr ⟨by linarith, by linarith, by linarith⟩)
      | exact Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)
      | exact Or.inr (Or.inr ⟨by linarith, by linarith, by linarith⟩)

theorem thm4_Lhexagon' : (TriplesR hexSet).Finite ∧ (TriplesR hexSet).ncard ≤ (144 * 121 ^ 4 + 2101 ^ 4) * 6 ^ 6 := by
  rw [← loopRegion_hexLoop]; exact thm4_Lhexagon

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.loopRegion_hexLoop
#print axioms Erdos634.Draft.LaczFormal4E.thm4_Lhexagon'
