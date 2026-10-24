-- Draft/LaczFormalDCG19Ear62.lean -- STEP E5 (interior): `interior_closedTri` (interior of the closed triangle = openTri), and the one-tile RegionDissection `oneTile`.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear61

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection
open Erdos634.Draft.LaczFormal4
open Fin.NatCast
open Erdos634.CertCoord (mkPt mkPt_zero mkPt_one)

namespace Erdos634.Draft.LaczFormal4E

theorem continuous_oriP (a b : Plane) : Continuous (fun x : Plane => oriP a b x) := by
  unfold oriP
  have h0 : Continuous (fun x : Plane => x 0) := (EuclideanSpace.proj (0 : Fin 2)).continuous
  have h1 : Continuous (fun x : Plane => x 1) := (EuclideanSpace.proj (1 : Fin 2)).continuous
  fun_prop

theorem pos_of_interior (a b : Plane) (hab : 0 < (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) (S : Set Plane)
    (hS : ∀ y ∈ S, 0 ≤ oriP a b y) (x : Plane) (hx : x ∈ interior S) : 0 < oriP a b x := by
  by_contra hneg
  push Not at hneg
  have h0 : oriP a b x = 0 := le_antisymm hneg (hS x (interior_subset hx))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  set N := (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 with hN
  set n : Plane := mkPt ((b 1 - a 1) / N) (-(b 0 - a 0) / N) with hn
  set s : ℝ := ε / (2 * (‖n‖ + 1)) with hs
  have hspos : 0 < s := by positivity
  have hdist : dist (x + s • n) x < ε := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hspos.le, hs]
    have : 0 < ‖n‖ + 1 := by positivity
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg n]
  have hmem := interior_subset (hball (show x + s • n ∈ Metric.ball x ε from hdist))
  have := hS _ hmem
  have e : oriP a b (x + s • n) = oriP a b x - s := by
    unfold oriP
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hn, mkPt_zero, mkPt_one]
    field_simp
    ring_nf
    rw [hN]; ring
  rw [e, h0] at this
  linarith

theorem interior_closedTri (u v w : Plane) (hA : 0 < oriP u v w) : interior (closedTri u v w) = openTri u v w := by
  have hne : ∀ a b : Plane, 0 < oriP a b (if a = u then w else u) ∨ True := fun _ _ => Or.inr trivial
  apply Set.Subset.antisymm
  · intro x hx
    have c1 : 0 < oriP v w u := by rw [oriP_cyc]; exact hA
    have c2 : 0 < oriP w u v := by rw [oriP_cyc, oriP_cyc]; exact hA
    have nz : ∀ a b c : Plane, 0 < oriP a b c → 0 < (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := by
      intro a b c h
      by_contra hle; push Not at hle
      have h0 : b 0 - a 0 = 0 := by nlinarith [sq_nonneg (b 0 - a 0), sq_nonneg (b 1 - a 1)]
      have h1 : b 1 - a 1 = 0 := by nlinarith [sq_nonneg (b 0 - a 0), sq_nonneg (b 1 - a 1)]
      unfold oriP at h; rw [h0, h1] at h; simp at h
    refine ⟨?_, ?_, ?_⟩
    · exact pos_of_interior u v (nz _ _ _ hA) _ (fun y hy => hy.1) x hx
    · exact pos_of_interior v w (nz _ _ _ c1) _ (fun y hy => hy.2.1) x hx
    · exact pos_of_interior w u (nz _ _ _ c2) _ (fun y hy => hy.2.2) x hx
  · have hopen : IsOpen (openTri u v w) := by
      have : openTri u v w = {x | 0 < oriP u v x} ∩ {x | 0 < oriP v w x} ∩ {x | 0 < oriP w u x} := by
        ext x; simp [openTri, and_assoc]
      rw [this]
      exact ((isOpen_lt continuous_const (continuous_oriP u v)).inter (isOpen_lt continuous_const (continuous_oriP v w))).inter
        (isOpen_lt continuous_const (continuous_oriP w u))
    exact interior_maximal (fun x hx => ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩) hopen

/-- One-tile region dissection of a ccw triangle. -/
noncomputable def oneTile (u v w : Plane) (hA : 0 < oriP u v w) : RegionDissection 1 where
  region := closedTri u v w
  tile := fun _ => triOf u v w hA
  covers := by simp only [carrier_triOf]; exact Set.iUnion_const _
  interiors_disjoint := by intro i j hij; exact absurd (Subsingleton.elim i j) hij

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.interior_closedTri
