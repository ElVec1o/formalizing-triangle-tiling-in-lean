import Mathlib
import Erdos634.Draft.Wk23ConvexAngleBridge2Wit
import Erdos634.Draft.LaczFormalDCG19Ear97
import Erdos634.Draft.LaczFormalDCG19Ear58
import Erdos634.Draft.LaczFormalDCG19Ear57

/-!
# The dart as a `SimpleLoop`, counter-clockwise, with `loopRegion dartLoop = Zd`

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Lemma 3), Beeson-Zhang.

`Wk23Lemma3NCWit` has the dart `Zd = Z1 ∪ Z2` (vertices `A(0,0), B(1,3), C(3,0), R(2,1)`) but only through `EdgeData` (the loop `Pd` there is
clockwise, `A → B → C → R`).  Here the dart is the `SimpleLoop` `dartLoop` with vertices `dv = [A, R, C, B]` (counter-clockwise: the shoelace sum is `+6`),
all fields proved (`nonadj`, `adj`, injectivity, proper corners), and the equality `loopRegion dartLoop = Zd` is PROVED from the winding numbers:
for `z` off the chord `[B,R]`, `windP dv z = twP (R,C,B) z + twP (B,A,R) z` (`windP_ear`), which is `1` on the two open triangles and `0` outside the closed ones.
-/

namespace Erdos634.Draft.Wk25DartLoop

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.CertCoord Erdos634.RegionDissection Erdos634.Laczkovich.L1990Loc
open Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk23Lemma3NCWit
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)

/-- vertices, counter-clockwise: `A, R, C, B`. -/
noncomputable def dv : Fin 4 → Plane := ![mkPt 0 0, mkPt 2 1, mkPt 3 0, mkPt 1 3]

theorem dv0 : dv 0 = mkPt 0 0 := rfl
theorem dv1 : dv 1 = mkPt 2 1 := rfl
theorem dv2 : dv 2 = mkPt 3 0 := rfl
theorem dv3 : dv 3 = mkPt 1 3 := rfl

theorem dv_inj : Function.Injective dv := by
  intro a b h
  fin_cases a <;> fin_cases b <;> (try simp only [Fin.reduceFinMk, Fin.isValue] at h) <;>
    first | rfl | (exfalso; have h0 := congrArg (fun p : Plane => p 0) h; have h1 := congrArg (fun p : Plane => p 1) h; revert h0 h1; norm_num [dv0, dv1, dv2, dv3, mkPt_zero, mkPt_one])

noncomputable def dartLoop : SimpleLoop 4 where
  v := dv
  three_le := by norm_num
  nonadj := by
    intro i j h1 h2 h3
    fin_cases i <;> fin_cases j <;> (try simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd] at h1 h2 h3 ⊢) <;> first
      | (exfalso; revert h1 h2 h3; decide)
      | (refine disj_of_sep _ _ _ _ (3 : ℝ) 2 (17 / 2) ?_ ?_ ?_ ?_; all_goals (norm_num [dv0, dv1, dv2, dv3, mkPt_zero, mkPt_one]; done))
      | (refine disj_of_sep _ _ _ _ (-3 : ℝ) 1 (-1 / 2) ?_ ?_ ?_ ?_; all_goals (norm_num [dv0, dv1, dv2, dv3, mkPt_zero, mkPt_one]; done))
      | (refine Disjoint.symm (disj_of_sep _ _ _ _ (3 : ℝ) 2 (17 / 2) ?_ ?_ ?_ ?_); all_goals (norm_num [dv0, dv1, dv2, dv3, mkPt_zero, mkPt_one]; done))
      | (refine Disjoint.symm (disj_of_sep _ _ _ _ (-3 : ℝ) 1 (-1 / 2) ?_ ?_ ?_ ?_); all_goals (norm_num [dv0, dv1, dv2, dv3, mkPt_zero, mkPt_one]; done))
  adj := by
    intro i
    fin_cases i
    all_goals
      (try simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd])
    all_goals
      first
      | (have := corner_inter (dv 0) (dv 1) (dv 2) (by unfold oriP; norm_num [dv0, dv1, dv2, dv3, mkPt_zero, mkPt_one]); simpa [dv0, dv1, dv2, dv3] using this)
      | (have := corner_inter (dv 1) (dv 2) (dv 3) (by unfold oriP; norm_num [dv0, dv1, dv2, dv3, mkPt_zero, mkPt_one]); simpa [dv0, dv1, dv2, dv3] using this)
      | (have := corner_inter (dv 2) (dv 3) (dv 0) (by unfold oriP; norm_num [dv0, dv1, dv2, dv3, mkPt_zero, mkPt_one]); simpa [dv0, dv1, dv2, dv3] using this)
      | (have := corner_inter (dv 3) (dv 0) (dv 1) (by unfold oriP; norm_num [dv0, dv1, dv2, dv3, mkPt_zero, mkPt_one]); simpa [dv0, dv1, dv2, dv3] using this)

theorem dartLoop_v : dartLoop.v = dv := rfl

/-- proper corners at every vertex. -/
theorem dart_corner : ∀ i : Fin 4, oriP (dartLoop.v (i - 1)) (dartLoop.v i) (dartLoop.v (i + 1)) ≠ 0 := by
  intro i
  fin_cases i <;> simp only [dartLoop_v, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd, Fin.reduceSub] <;>
    (unfold oriP; norm_num [dv0, dv1, dv2, dv3, mkPt_zero, mkPt_one])

/-- counter-clockwise: positive shoelace sum (as in `SimplePoly.ccw`). -/
theorem dart_shoelace : 0 < ∑ i : Fin 4, ((dv i 0) * (dv (i + 1) 1) - (dv (i + 1) 0) * (dv i 1)) := by
  simp only [Fin.sum_univ_four, Fin.reduceAdd, Fin.isValue, dv0, dv1, dv2, dv3, mkPt_zero, mkPt_one]
  norm_num

/-! ## orientation determinants -/

theorem o_BA (z : Plane) : oriP (dv 3) (dv 0) z = 3 * z 0 - z 1 := by simp only [oriP, dv3, dv0, mkPt_zero, mkPt_one]; ring
theorem o_AR (z : Plane) : oriP (dv 0) (dv 1) z = 2 * z 1 - z 0 := by simp only [oriP, dv0, dv1, mkPt_zero, mkPt_one]; ring
theorem o_RB (z : Plane) : oriP (dv 1) (dv 3) z = 5 - 2 * z 0 - z 1 := by simp only [oriP, dv1, dv3, mkPt_zero, mkPt_one]; ring
theorem o_RC (z : Plane) : oriP (dv 1) (dv 2) z = z 0 + z 1 - 3 := by simp only [oriP, dv1, dv2, mkPt_zero, mkPt_one]; ring
theorem o_CB (z : Plane) : oriP (dv 2) (dv 3) z = 9 - 3 * z 0 - 2 * z 1 := by simp only [oriP, dv2, dv3, mkPt_zero, mkPt_one]; ring
theorem o_BR (z : Plane) : oriP (dv 3) (dv 1) z = 2 * z 0 + z 1 - 5 := by simp only [oriP, dv3, dv1, mkPt_zero, mkPt_one]; ring

theorem hA1 : 0 < oriP (dv 3) (dv 0) (dv 1) := by simp only [oriP, dv3, dv0, dv1, mkPt_zero, mkPt_one]; norm_num
theorem hA2 : 0 < oriP (dv 1) (dv 2) (dv 3) := by simp only [oriP, dv1, dv2, dv3, mkPt_zero, mkPt_one]; norm_num

/-- the winding number of the dart off the chord `[B,R]`: sum of the two triangle windings (ear cut at `A`). -/
theorem windP_dv (z : Plane) (hz : z ∉ segment ℝ (dv 3) (dv 1)) :
    windP dv z = twP (dv 1) (dv 2) (dv 3) z + twP (dv 3) (dv 0) (dv 1) z := by
  have h := windP_ear 1 dv z hz
  have e : windP (fun j : Fin (1 + 2) => dv j.succ) z = twP (dv 1) (dv 2) (dv 3) z := by
    rw [twP_eq_wind]
    unfold windP
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [e] at h
  exact h

theorem edge_sub_frontier : edgeSetP dv ⊆ frontier Zd := by
  intro z hz
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hz
  fin_cases i
  · have := edgeData_Zd.seg_front 3
    have e : segment ℝ (dv 0) (dv (0 + 1)) = segment ℝ (Pd 3) (Qd 3) := by
      rw [segment_symm]; simp [dv0, dv1, Pd, Qd]
    simp only [Fin.zero_eta, Fin.isValue] at hi
    exact this (by rw [← e]; exact hi)
  · have := edgeData_Zd.seg_front 2
    have e : segment ℝ (dv 1) (dv (1 + 1)) = segment ℝ (Pd 2) (Qd 2) := by
      rw [segment_symm]; simp [dv1, dv2, Pd, Qd]
    exact this (by rw [← e]; exact hi)
  · have := edgeData_Zd.seg_front 1
    have e : segment ℝ (dv 2) (dv (2 + 1)) = segment ℝ (Pd 1) (Qd 1) := by
      rw [segment_symm]; simp [dv2, dv3, Pd, Qd]
    exact this (by rw [← e]; exact hi)
  · have := edgeData_Zd.seg_front 0
    have e : segment ℝ (dv 3) (dv (3 + 1)) = segment ℝ (Pd 0) (Qd 0) := by
      rw [segment_symm]; simp [dv3, dv0, Pd, Qd]
    exact this (by rw [← e]; exact hi)

theorem mem_closure_seg {S : Set Plane} (q c : Plane)
    (h : ∀ s : ℝ, 0 < s → s ≤ 1 → q + s • (c - q) ∈ S) : q ∈ closure S := by
  rw [mem_closure_iff]
  intro o ho hqo
  obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.1 ho q hqo
  obtain ⟨δ, hδ, hb⟩ := Erdos634.Draft.Wk23ConvexAngleBridge.small_step q (c - q) hr
  have ht0 : 0 < min (δ / 2) 1 := lt_min (by linarith) one_pos
  have htδ : |min (δ / 2) 1| < δ := by
    rw [abs_of_pos ht0]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  exact ⟨q + min (δ / 2) 1 • (c - q), hrb (hb _ htδ), h _ ht0 (min_le_right _ _)⟩

/-- the winding set. -/
def WS : Set Plane := {z | z ∉ edgeSetP dv ∧ windP dv z ≠ 0}

theorem O1_wind {p : Plane} (hp : p ∈ O1) : p ∈ WS := by
  obtain ⟨h1, h2, h3⟩ := hp
  have hint : p ∈ interior Zd := interior_of_open isOpen_O1 O1_sub ⟨h1, h2, h3⟩
  have hE : p ∉ edgeSetP dv := fun h => (edge_sub_frontier h).2 hint
  have hc : p ∉ segment ℝ (dv 3) (dv 1) := by
    intro hm
    have := oriP_seg_zero _ _ _ hm
    rw [o_BR] at this
    linarith
  refine ⟨hE, ?_⟩
  rw [windP_dv p hc]
  have t1 : twP (dv 3) (dv 0) (dv 1) p = 1 := twP_in _ _ _ _ (by rw [o_BA]; exact h1) (by rw [o_AR]; exact h3) (by rw [o_RB]; exact h2)
  have t2 : twP (dv 1) (dv 2) (dv 3) p = 0 := twP_out _ _ _ _ hA2 (Or.inr (Or.inr (by rw [o_BR]; linarith)))
  rw [t1, t2]; norm_num

theorem O2_wind {p : Plane} (hp : p ∈ O2) : p ∈ WS := by
  obtain ⟨h1, h2, h3⟩ := hp
  have hint : p ∈ interior Zd := interior_of_open isOpen_O2 O2_sub ⟨h1, h2, h3⟩
  have hE : p ∉ edgeSetP dv := fun h => (edge_sub_frontier h).2 hint
  have hc : p ∉ segment ℝ (dv 3) (dv 1) := by
    intro hm
    have := oriP_seg_zero _ _ _ hm
    rw [o_BR] at this
    linarith
  refine ⟨hE, ?_⟩
  rw [windP_dv p hc]
  have t1 : twP (dv 1) (dv 2) (dv 3) p = 1 := twP_in _ _ _ _ (by rw [o_RC]; exact h3) (by rw [o_CB]; exact h1) (by rw [o_BR]; exact h2)
  have t2 : twP (dv 3) (dv 0) (dv 1) p = 0 := twP_out _ _ _ _ hA1 (Or.inr (Or.inr (by rw [o_RB]; linarith)))
  rw [t1, t2]; norm_num

theorem loopRegion_dart : loopRegion dartLoop = Zd := by
  show closure WS = Zd
  apply Set.Subset.antisymm
  · apply closure_minimal _ isClosed_Zd
    rintro z ⟨hzE, hw⟩
    by_cases hc : z ∈ segment ℝ (dv 3) (dv 1)
    · have hB : dv 3 ∈ Z1 := by simp only [Z1, Set.mem_setOf_eq, dv3, mkPt_zero, mkPt_one]; norm_num
      have hR : dv 1 ∈ Z1 := by simp only [Z1, Set.mem_setOf_eq, dv1, mkPt_zero, mkPt_one]; norm_num
      exact Or.inl (convex_Z1.segment_subset hB hR hc)
    · rw [windP_dv z hc] at hw
      by_contra hnZ
      have n1 : ¬ (0 ≤ 3 * z 0 - z 1 ∧ 0 ≤ 5 - 2 * z 0 - z 1 ∧ 0 ≤ 2 * z 1 - z 0) := fun h => hnZ (Or.inl h)
      have n2 : ¬ (0 ≤ 9 - 3 * z 0 - 2 * z 1 ∧ 0 ≤ 2 * z 0 + z 1 - 5 ∧ 0 ≤ z 0 + z 1 - 3) := fun h => hnZ (Or.inr h)
      apply hw
      have t1 : twP (dv 3) (dv 0) (dv 1) z = 0 := by
        refine twP_out _ _ _ _ hA1 ?_
        rw [o_BA, o_AR, o_RB]
        by_contra hh
        push_neg at hh
        exact n1 ⟨hh.1, hh.2.2, hh.2.1⟩
      have t2 : twP (dv 1) (dv 2) (dv 3) z = 0 := by
        refine twP_out _ _ _ _ hA2 ?_
        rw [o_RC, o_CB, o_BR]
        by_contra hh
        push_neg at hh
        exact n2 ⟨hh.2.1, hh.2.2, hh.1⟩
      rw [t1, t2]; norm_num
  · intro q hq
    rcases hq with hq | hq
    · obtain ⟨a1, a2, a3⟩ := hq
      refine mem_closure_seg q (mkPt 1 (4 / 3)) fun s hs0 hs1 => O1_wind ?_
      simp only [O1, Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, mkPt_zero, mkPt_one]
      refine ⟨?_, ?_, ?_⟩ <;>
        nlinarith [mul_nonneg (sub_nonneg.2 hs1) a1, mul_nonneg (sub_nonneg.2 hs1) a2, mul_nonneg (sub_nonneg.2 hs1) a3]
    · obtain ⟨a1, a2, a3⟩ := hq
      refine mem_closure_seg q (mkPt 2 (4 / 3)) fun s hs0 hs1 => O2_wind ?_
      simp only [O2, Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, mkPt_zero, mkPt_one]
      refine ⟨?_, ?_, ?_⟩ <;>
        nlinarith [mul_nonneg (sub_nonneg.2 hs1) a1, mul_nonneg (sub_nonneg.2 hs1) a2, mul_nonneg (sub_nonneg.2 hs1) a3]

end Erdos634.Draft.Wk25DartLoop

#print axioms Erdos634.Draft.Wk25DartLoop.dartLoop
#print axioms Erdos634.Draft.Wk25DartLoop.dart_corner
#print axioms Erdos634.Draft.Wk25DartLoop.dart_shoelace
#print axioms Erdos634.Draft.Wk25DartLoop.loopRegion_dart
