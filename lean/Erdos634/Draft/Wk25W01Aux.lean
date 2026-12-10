import Mathlib
import Erdos634.Draft.Wk25Shoe
import Erdos634.Draft.Wk23ConvexAngleBridge

/-!
# Winding values `{0,1}`: auxiliary facts for the induction `shoelace > 0 ⇒ windP ∈ {0,1}`

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (DCG 19 (1998), Thm 4; DCG 48 (2012), Sect. 6), Beeson-Zhang.

* `exists_wind_one`, `exists_wind_neg`: a loop whose lexicographically minimal vertex has a positive (resp. negative) ear has a point off the loop
  with winding number `+1` (resp. `-1`) (transport of `WN.lexmin_wind`, `revLoop`);
* `lex_ear_pos`: if the winding values are in `{0,1}` the ear at the lexicographically minimal vertex is positive;
* `exists_openTri_near`: every point of a closed ccw triangle is a limit of points of the open triangle;
* `W01_cut`: in the empty-ear situation, the cut loop again has winding values in `{0,1}` (from `ear_wind` and local constancy of the winding number).
-/

namespace Erdos634.Draft.Wk25W01Aux

open scoped Classical Fin.NatCast
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)

/-- the winding number of the vertex loop `f` takes only the values `0` and `1` off the polygon. -/
def W01 {n : ℕ} [NeZero n] (f : Fin n → Plane) : Prop := ∀ z, z ∉ edgeSetP f → windP f z = 0 ∨ windP f z = 1

theorem exists_wind_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (Q : SimpleLoop n) (hinj : Function.Injective Q.v) (i : Fin n)
    (hlex : ∀ j, (Q.v i) 0 < (Q.v j) 0 ∨ ((Q.v i) 0 = (Q.v j) 0 ∧ (Q.v i) 1 ≤ (Q.v j) 1))
    (hA : 0 < oriP (Q.v (i - 1)) (Q.v i) (Q.v (i + 1))) :
    ∃ z, z ∉ edgeSetP Q.v ∧ windP Q.v z = 1 := by
  have hsC := (Erdos634.Draft.LaczFormal.WN.simplePolyP_iff Q.v).1 (simplePolyP_of_loop Q)
  have hinjC : Function.Injective (fun j => Erdos634.Draft.LaczFormal.WN.toC (Q.v j)) :=
    fun a b h => hinj (Erdos634.Draft.LaczFormal.WN.toC.injective h)
  have hlexC : ∀ j, (Erdos634.Draft.LaczFormal.WN.toC (Q.v i)).re < (Erdos634.Draft.LaczFormal.WN.toC (Q.v j)).re ∨
      ((Erdos634.Draft.LaczFormal.WN.toC (Q.v i)).re = (Erdos634.Draft.LaczFormal.WN.toC (Q.v j)).re ∧
        (Erdos634.Draft.LaczFormal.WN.toC (Q.v i)).im ≤ (Erdos634.Draft.LaczFormal.WN.toC (Q.v j)).im) := by
    intro j; simp only [Erdos634.Draft.LaczFormal4E.toC_re, Erdos634.Draft.LaczFormal4E.toC_im]; exact hlex j
  have hAC : 0 < Erdos634.Draft.LaczFormal.WN.crs (Erdos634.Draft.LaczFormal.WN.toC (Q.v (i + 1)) - Erdos634.Draft.LaczFormal.WN.toC (Q.v i))
      (Erdos634.Draft.LaczFormal.WN.toC (Q.v (i - 1)) - Erdos634.Draft.LaczFormal.WN.toC (Q.v i)) := by
    unfold Erdos634.Draft.LaczFormal.WN.crs
    simp only [Complex.sub_re, Complex.sub_im, Erdos634.Draft.LaczFormal4E.toC_re, Erdos634.Draft.LaczFormal4E.toC_im]
    unfold oriP at hA
    nlinarith [hA]
  obtain ⟨z0, hz0, hw0⟩ := Erdos634.Draft.LaczFormal.WN.lexmin_wind _ hsC hinjC hn i hlexC hAC
  refine ⟨Erdos634.Draft.LaczFormal.WN.toC.symm z0, ?_, ?_⟩
  · rw [Erdos634.Draft.LaczFormal.WN.mem_edgeSetP_iff, LinearIsometryEquiv.apply_symm_apply]; exact hz0
  · unfold Erdos634.Draft.LaczFormal.WN.windP
    rw [LinearIsometryEquiv.apply_symm_apply]; exact hw0

theorem exists_wind_neg {n : ℕ} [NeZero n] (hn : 3 ≤ n) (Q : SimpleLoop n) (hinj : Function.Injective Q.v) (i : Fin n)
    (hlex : ∀ j, (Q.v i) 0 < (Q.v j) 0 ∨ ((Q.v i) 0 = (Q.v j) 0 ∧ (Q.v i) 1 ≤ (Q.v j) 1))
    (hneg : oriP (Q.v (i - 1)) (Q.v i) (Q.v (i + 1)) < 0) :
    ∃ z, z ∉ edgeSetP Q.v ∧ windP Q.v z = -1 := by
  have hinjR : Function.Injective (revLoop Q).v := fun a b h => neg_injective (hinj h)
  have e2 : (revLoop Q).v (-i) = Q.v i := by show Q.v (-(-i)) = _; rw [neg_neg]
  have hlexR : ∀ j, ((revLoop Q).v (-i)) 0 < ((revLoop Q).v j) 0 ∨
      (((revLoop Q).v (-i)) 0 = ((revLoop Q).v j) 0 ∧ ((revLoop Q).v (-i)) 1 ≤ ((revLoop Q).v j) 1) := by
    intro j
    have := hlex (-j)
    have e' : (revLoop Q).v j = Q.v (-j) := rfl
    rw [e2, e']; exact this
  have hAR : 0 < oriP ((revLoop Q).v (-i - 1)) ((revLoop Q).v (-i)) ((revLoop Q).v (-i + 1)) := by
    have e1 : (revLoop Q).v (-i - 1) = Q.v (i + 1) := by show Q.v (-(-i - 1)) = _; congr 1; abel
    have e3 : (revLoop Q).v (-i + 1) = Q.v (i - 1) := by show Q.v (-(-i + 1)) = _; congr 1; abel
    rw [e1, e2, e3, oriP_swap]; linarith
  obtain ⟨z, hz, hw⟩ := exists_wind_one hn (revLoop Q) hinjR (-i) hlexR hAR
  have hz' : z ∉ edgeSetP Q.v := by rwa [edgeSetP_rev] at hz
  refine ⟨z, hz', ?_⟩
  have := windP_rev Q z hz'
  rw [hw] at this; linarith

theorem ear_eq {m : ℕ} (P : SimpleLoop (m + 3)) :
    oriP (VNL P (m + 2)) (VNL P 0) (VNL P 1) = oriP (P.v (0 - 1)) (P.v 0) (P.v (0 + 1)) := by
  have h1 : (0 : Fin (m + 3)) - 1 = ((m + 2 : ℕ) : Fin (m + 3)) := by
    rw [zero_sub]
    have hk : ((m + 2 : ℕ) : Fin (m + 3)) + 1 = 0 := by rw [← Nat.cast_succ]; exact Fin.natCast_self (m + 3)
    exact (eq_neg_of_add_eq_zero_left hk).symm
  rw [h1, zero_add, VN_zeroL, VN_oneL]
  rfl

theorem lex_ear_pos {m : ℕ} (P : SimpleLoop (m + 3)) (hinj : Function.Injective P.v) (hW : W01 P.v)
    (hlex : ∀ j : ℕ, j < m + 3 → (VNL P 0) 0 < (VNL P j) 0 ∨ ((VNL P 0) 0 = (VNL P j) 0 ∧ (VNL P 0) 1 ≤ (VNL P j) 1)) :
    0 < oriP (VNL P (m + 2)) (VNL P 0) (VNL P 1) := by
  have hne := nondeg_lexmin' P hinj hlex
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · exfalso
    rw [ear_eq] at hneg
    obtain ⟨z, hz, hw⟩ := exists_wind_neg (by omega) P hinj 0 (lexP P hlex) hneg
    rcases hW z hz with h | h <;> (rw [hw] at h; norm_num at h)
  · exact hpos

theorem exists_openTri_near {u v w z : Plane} (hA : 0 < oriP u v w) (hz : z ∈ closedTri u v w) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ openTri u v w, dist y z < ε := by
  set c : Plane := (1 / 3 : ℝ) • (u + v + w) with hc
  have c1 : oriP u v c = oriP u v w / 3 := by
    unfold oriP; simp only [hc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have c2 : oriP v w c = oriP u v w / 3 := by
    unfold oriP; simp only [hc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have c3 : oriP w u c = oriP u v w / 3 := by
    unfold oriP; simp only [hc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  obtain ⟨δ, hδ, hb⟩ := Erdos634.Draft.Wk23ConvexAngleBridge.small_step z (c - z) hε
  set t : ℝ := min (δ / 2) 1 with ht
  have ht0 : 0 < t := lt_min (by linarith) one_pos
  have ht1 : t ≤ 1 := min_le_right _ _
  have htδ : |t| < δ := by rw [abs_of_pos ht0]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hy : z + t • (c - z) = (1 - t) • z + t • c := by module
  have hpos : 0 < t * (oriP u v w / 3) := mul_pos ht0 (div_pos hA (by norm_num))
  refine ⟨z + t • (c - z), ?_, Metric.mem_ball.1 (hb t htδ)⟩
  rw [hy]
  obtain ⟨h1, h2, h3⟩ := hz
  refine ⟨?_, ?_, ?_⟩
  · rw [oriP_comb u v z c (1 - t) t (by ring), c1]
    have := mul_nonneg (sub_nonneg.2 ht1) h1
    linarith
  · rw [oriP_comb v w z c (1 - t) t (by ring), c2]
    have := mul_nonneg (sub_nonneg.2 ht1) h2
    linarith
  · rw [oriP_comb w u z c (1 - t) t (by ring), c3]
    have := mul_nonneg (sub_nonneg.2 ht1) h3
    linarith

theorem W01_cut {m : ℕ} (hm : 1 ≤ m) (P : SimpleLoop (m + 3)) (hA : 0 < oriP (VNL P (m + 2)) (VNL P 0) (VNL P 1))
    (hleft : ∀ i : Fin (m + 3), (VNL P 0) 0 ≤ (P.v i) 0)
    (hempty : ∀ t : ℕ, 2 ≤ t → t ≤ m + 1 → OutTri (VNL P (m + 2)) (VNL P 0) (VNL P 1) (VNL P t))
    (hW : W01 P.v) : W01 (cutLoop P hm hA hempty).v := by
  obtain ⟨E1, E2⟩ := ear_wind P hA hleft hempty
  have hQ : (cutLoop P hm hA hempty).v = fun j : Fin (m + 2) => P.v j.succ := rfl
  rw [hQ]
  intro z hz
  by_cases hout : OutTri (VNL P (m + 2)) (VNL P 0) (VNL P 1) z
  · have hzP : z ∉ edgeSetP P.v := by
      intro h
      rcases edgeP_sub P hA h with h' | h'
      · exact hz h'
      · rcases hout with h1 | h1 | h1
        · exact absurd h'.1 (not_le.2 h1)
        · exact absurd h'.2.1 (not_le.2 h1)
        · exact absurd h'.2.2 (not_le.2 h1)
    rw [← E2 z hout]; exact hW z hzP
  · left
    have hcl : z ∈ closedTri (VNL P (m + 2)) (VNL P 0) (VNL P 1) := by
      unfold OutTri at hout
      push Not at hout
      exact ⟨hout.1, hout.2.1, hout.2.2⟩
    obtain ⟨ε, hε, hlc⟩ := windP_locConst (fun j : Fin (m + 2) => P.v j.succ) z hz
    obtain ⟨y, hy, hyd⟩ := exists_openTri_near hA hcl hε
    have := (hlc y hyd).2
    rw [← this]
    exact (E1 y hy).1

end Erdos634.Draft.Wk25W01Aux

#print axioms Erdos634.Draft.Wk25W01Aux.exists_wind_one
#print axioms Erdos634.Draft.Wk25W01Aux.exists_wind_neg
#print axioms Erdos634.Draft.Wk25W01Aux.lex_ear_pos
#print axioms Erdos634.Draft.Wk25W01Aux.exists_openTri_near
#print axioms Erdos634.Draft.Wk25W01Aux.W01_cut
