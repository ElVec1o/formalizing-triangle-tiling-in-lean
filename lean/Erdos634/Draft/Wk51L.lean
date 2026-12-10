import Erdos634.Draft.Wk51K
import Erdos634.Draft.Wk25LeftCollar

/-!
# Wk51L: winding number one to the left of an edge, and constancy on convex sets off the polygon (DCG 19 Lemma 7, atom R5, winding part)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7;
Beeson-Zhang style jump lemma `WN3.wind_jump`; the proof of `left_one` follows `Wk25LeftCollar.leftCollar_of_W01` but keeps the value `windP = 1` and works at a prescribed `t`.
* `left_one`: for an injective `SimpleLoop` with winding numbers in `{0,1}`, `0 < t < 1`: for all small `s > 0` the point `V_j + t (V_{j+1} - V_j) + s rot (V_{j+1} - V_j)` is off the polygon with winding number `1`.
* `windP_const_convex`: the winding number is constant on a convex set that misses the polygon.
* `Tin_convex`: `Tin H j` is convex.
-/

namespace Erdos634.Draft.Wk51

open scoped Classical Fin.NatCast Topology Filter RealInnerProductSpace
open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.LaczFormal.Thm21
open Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk25W01Aux Erdos634.Draft.Wk23ConvexAngleBridge2 Erdos634.Draft.Wk25LeftCollar
open Erdos634.Draft.Wk48 Erdos634.Draft.Wk48B Erdos634.Draft.Wk49 Erdos634.Draft.Wk50
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP wind edgeSet sidePt mem_segment_toC mem_edgeSetP_iff)
local notation "tC" => Erdos634.Draft.LaczFormal.WN.toC

theorem left_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (P : SimpleLoop n) (hinj : Function.Injective P.v) (hW : W01 P.v) (j : Fin n)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ u' : ℝ, 0 < u' ∧ ∀ s : ℝ, 0 < s → s < u' →
      P.v j + t • (P.v (j + 1) - P.v j) + s • rot (P.v (j + 1) - P.v j) ∉ edgeSetP P.v ∧
      windP P.v (P.v j + t • (P.v (j + 1) - P.v j) + s • rot (P.v (j + 1) - P.v j)) = 1 := by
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
  refine ⟨hLn, ?_⟩
  rcases hW zR hRn with h | h
  · rw [hwL, h]; norm_num
  · have := hW zL hLn
    rcases this with h' | h' <;> (rw [hwL, h] at h'; norm_num at h')

theorem windP_const_convex {n : ℕ} [NeZero n] (f : Fin n → Plane) {S : Set Plane} (hS : Convex ℝ S)
    (hE : ∀ z ∈ S, z ∉ edgeSetP f) {a b : Plane} (ha : a ∈ S) (hb : b ∈ S) : windP f a = windP f b := by
  unfold Erdos634.Draft.LaczFormal.WN.windP
  refine Erdos634.Draft.LaczFormal.WN.wind_const_segment (fun i => tC (f i)) (fun w hw hwE => ?_)
  have hw' : Erdos634.Draft.LaczFormal.WN.toC.symm w ∈ segment ℝ a b := by
    rw [mem_segment_toC]; simpa using hw
  have hwS : Erdos634.Draft.LaczFormal.WN.toC.symm w ∈ S := hS.segment_subset ha hb hw'
  apply hE _ hwS
  rw [mem_edgeSetP_iff]
  simpa using hwE

section
variable {γ δ : ℝ} {B : PolyA γ δ} {y : Bool} {t : List Bool} {m : ℕ}

theorem Tin_convex (H : RedOK B y t m) (j : ℕ) : Convex ℝ (Tin H j) := by
  intro z1 h1 z2 h2 a b ha hb hab i
  have e : oriP ((trapB H j).v i) ((trapB H j).v (i + 1)) (a • z1 + b • z2) =
      a * oriP ((trapB H j).v i) ((trapB H j).v (i + 1)) z1 + b * oriP ((trapB H j).v i) ((trapB H j).v (i + 1)) z2 := by
    unfold oriP
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hb' : b = 1 - a := by linarith
    subst hb'
    ring
  rw [e]
  have p1 := h1 i
  have p2 := h2 i
  rcases ha.lt_or_eq with ha' | ha'
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' p1) (mul_nonneg hb p2.le)
  · rw [← ha'] at hab
    have : b = 1 := by linarith
    rw [← ha', this]; simpa using p2

end

end Erdos634.Draft.Wk51
