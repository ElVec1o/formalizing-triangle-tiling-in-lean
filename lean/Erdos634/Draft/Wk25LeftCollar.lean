import Mathlib
import Erdos634.Draft.Wk25ShoeW01
import Erdos634.Draft.Wk23ConvexAngleBridge2

/-!
# `LeftCollar` from winding values in `{0,1}`

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Lemma 3), Beeson-Zhang.

`leftCollar_of_W01`: for an injective `SimpleLoop` whose winding number takes only the values `0,1` off the polygon, at every vertex `v j` the interior
(`loopRegion`) lies on the LEFT of the outgoing edge: the collar `v j + t (v (j+1) - v j) + s rot (v (j+1) - v j)`, `0 < t < 1`, `0 < s < b(t)`, lies in `loopRegion P`.
Proof: the point on the edge at parameter `t` lies on no other edge (`adj`, `nonadj`), so by `wind_jump` the winding number just to the left is one more than
just to the right; both are in `{0,1}`, so the left one is `1`, and a point off the polygon with nonzero winding number lies in `loopRegion`.
-/

namespace Erdos634.Draft.Wk25LeftCollar

open scoped Classical Fin.NatCast Topology Filter
open Erdos634.Geometry Erdos634.CertCoord
open Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk25W01Aux Erdos634.Draft.Wk23ConvexAngleBridge2
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP wind edgeSet sidePt mem_segment_toC mem_edgeSetP_iff)
local notation "tC" => Erdos634.Draft.LaczFormal.WN.toC

/-- the point `a + t (b - a)` is neither endpoint of `[a,b]` for `0 < t < 1`, `a ≠ b`. -/
theorem no_endpoint {a b : Plane} (hab : b ≠ a) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    a + t • (b - a) ≠ a ∧ a + t • (b - a) ≠ b := by
  constructor
  · intro h
    apply hab
    have h0 := congrArg (fun p : Plane => p 0) h
    have h1 := congrArg (fun p : Plane => p 1) h
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h0 h1
    have e0 : t * (b 0 - a 0) = 0 := by linarith
    have e1 : t * (b 1 - a 1) = 0 := by linarith
    have f0 := (mul_eq_zero.1 e0).resolve_left ht0.ne'
    have f1 := (mul_eq_zero.1 e1).resolve_left ht0.ne'
    exact Erdos634.Laczkovich.L1990Loc.plane_ext (by linarith) (by linarith)
  · intro h
    apply hab
    have h0 := congrArg (fun p : Plane => p 0) h
    have h1 := congrArg (fun p : Plane => p 1) h
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h0 h1
    have e0 : (1 - t) * (b 0 - a 0) = 0 := by linarith
    have e1 : (1 - t) * (b 1 - a 1) = 0 := by linarith
    have f0 := (mul_eq_zero.1 e0).resolve_left (by linarith)
    have f1 := (mul_eq_zero.1 e1).resolve_left (by linarith)
    exact Erdos634.Laczkovich.L1990Loc.plane_ext (by linarith) (by linarith)

theorem toC_side (a u : Plane) (t s : ℝ) :
    tC (a + t • u + s • rot u) = sidePt (tC a) (tC (a + u)) t s := by
  apply Complex.ext
  · simp [Erdos634.Draft.LaczFormal4E.toC_re, Erdos634.Draft.LaczFormal4E.toC_im, sidePt, rot, mkPt_zero, mkPt_one]
  · simp [Erdos634.Draft.LaczFormal4E.toC_re, Erdos634.Draft.LaczFormal4E.toC_im, sidePt, rot, mkPt_zero, mkPt_one]
    try ring

theorem leftCollar_of_W01 {n : ℕ} [NeZero n] (hn : 3 ≤ n) (P : SimpleLoop n) (hinj : Function.Injective P.v) (hW : W01 P.v) (j : Fin n) :
    LeftCollar (loopRegion P) (P.v j) (P.v (j + 1) - P.v j) := by
  refine ⟨1, one_pos, fun t ht0 ht1 => ?_⟩
  have hne : P.v (j + 1) ≠ P.v j := fun h => Erdos634.Draft.LaczFormal.WN.fin_add_one_ne (by omega) j (hinj h)
  have hd : tC (P.v (j + 1)) - tC (P.v j) ≠ 0 := sub_ne_zero.2 (fun h => hne (Erdos634.Draft.LaczFormal.WN.toC.injective h))
  have hab : P.v j + (P.v (j + 1) - P.v j) = P.v (j + 1) := by abel
  have hx0 : tC (P.v j + t • (P.v (j + 1) - P.v j) + (0 : ℝ) • rot (P.v (j + 1) - P.v j)) =
      sidePt (tC (P.v j)) (tC (P.v (j + 1))) t 0 := by
    rw [toC_side, hab]
  have hxs : P.v j + t • (P.v (j + 1) - P.v j) ∈ segment ℝ (P.v j) (P.v (j + 1)) := by
    rw [segment_eq_image']
    exact ⟨t, ⟨ht0.le, ht1.le⟩, rfl⟩
  have hother : ∀ k : Fin n, k ≠ j → sidePt (tC (P.v j)) (tC (P.v (j + 1))) t 0 ∉ segment ℝ (tC (P.v k)) (tC (P.v (k + 1))) := by
    intro k hk hmem
    rw [← hx0, zero_smul, add_zero, ← mem_segment_toC] at hmem
    have hne' := no_endpoint hne ht0 ht1
    by_cases hk1 : k = j + 1
    · subst hk1
      have e : j + 1 + 1 = j + 2 := by rw [add_assoc, one_add_one_eq_two]
      rw [e] at hmem
      have hm : P.v j + t • (P.v (j + 1) - P.v j) ∈ segment ℝ (P.v j) (P.v (j + 1)) ∩ segment ℝ (P.v (j + 1)) (P.v (j + 2)) := ⟨hxs, hmem⟩
      rw [P.adj j] at hm
      exact hne'.2 (Set.mem_singleton_iff.1 hm)
    · by_cases hk2 : k + 1 = j
      · have e2 : k + 2 = j + 1 := by rw [← hk2, add_assoc, one_add_one_eq_two]
        have hm : P.v j + t • (P.v (j + 1) - P.v j) ∈ segment ℝ (P.v k) (P.v (k + 1)) ∩ segment ℝ (P.v (k + 1)) (P.v (k + 2)) :=
          ⟨hmem, by rw [hk2, e2]; exact hxs⟩
        rw [P.adj k, hk2] at hm
        exact hne'.1 (Set.mem_singleton_iff.1 hm)
      · exact Set.disjoint_left.1 (P.nonadj j k hk hk1 hk2) hxs hmem
  have hjump := Erdos634.Draft.LaczFormal.WN.wind_jump (fun i => tC (P.v i)) j hd ht0 ht1 hother
  obtain ⟨u', hu', hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hjump
  refine ⟨u', hu', fun s hs0 hs1 => ?_⟩
  obtain ⟨hL, hR, hjmp⟩ := hsub ⟨hs0, hs1⟩
  have eL : tC (P.v j + t • (P.v (j + 1) - P.v j) + s • rot (P.v (j + 1) - P.v j)) =
      sidePt (tC (P.v j)) (tC (P.v (j + 1))) t s := by rw [toC_side, hab]
  have eR : tC (P.v j + t • (P.v (j + 1) - P.v j) + (-s) • rot (P.v (j + 1) - P.v j)) =
      sidePt (tC (P.v j)) (tC (P.v (j + 1))) t (-s) := by rw [toC_side, hab]
  set zL : Plane := P.v j + t • (P.v (j + 1) - P.v j) + s • rot (P.v (j + 1) - P.v j) with hzL
  set zR : Plane := P.v j + t • (P.v (j + 1) - P.v j) + (-s) • rot (P.v (j + 1) - P.v j) with hzR
  have hLn : zL ∉ edgeSetP P.v := fun h => hL (by rw [← eL]; exact (mem_edgeSetP_iff P.v zL).1 h)
  have hRn : zR ∉ edgeSetP P.v := fun h => hR (by rw [← eR]; exact (mem_edgeSetP_iff P.v zR).1 h)
  have hwL : windP P.v zL = windP P.v zR + 1 := by
    unfold Erdos634.Draft.LaczFormal.WN.windP
    rw [eL, eR]; exact hjmp
  have hne0 : windP P.v zL ≠ 0 := by
    intro h0
    rcases hW zR hRn with h | h <;> (rw [h0] at hwL; linarith)
  unfold loopRegion
  exact subset_closure ⟨hLn, hne0⟩

end Erdos634.Draft.Wk25LeftCollar

#print axioms Erdos634.Draft.Wk25LeftCollar.leftCollar_of_W01
