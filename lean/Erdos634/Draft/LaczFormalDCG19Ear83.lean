-- Draft/LaczFormalDCG19Ear83.lean -- H2 (jump lemma): `exists_inside_near`.  For a polygon Q with winding values in {0,1}, an edge point X interior to an edge and on no other edge has points y arbitrarily close to X,
--   off the polygon, with windP Q y = 1 (wind_jump: left side = right side + 1, both in {0,1}).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 48 (2012), Sect. 6), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear82

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4
open Fin.NatCast
open Filter Topology
open Erdos634.Draft.LaczFormal.WN (windP wind edgeSetP edgeSet sidePt wind_jump)
local notation "tC" => Erdos634.Draft.LaczFormal.WN.toC

namespace Erdos634.Draft.LaczFormal4E

theorem exists_inside_near {n : ℕ} [NeZero n] (Q : SimpleLoop n)
    (hq01 : ∀ z, z ∉ edgeSetP Q.v → windP Q.v z = 0 ∨ windP Q.v z = 1) (i : Fin n) (hd : Q.v (i + 1) ≠ Q.v i)
    (X : Plane) (hX : X ∈ segment ℝ (Q.v i) (Q.v (i + 1))) (h1 : X ≠ Q.v i) (h2 : X ≠ Q.v (i + 1))
    (hother : ∀ j, j ≠ i → X ∉ segment ℝ (Q.v j) (Q.v (j + 1))) (ε : ℝ) (hε : 0 < ε) :
    ∃ y, dist y X < ε ∧ y ∉ edgeSetP Q.v ∧ windP Q.v y = 1 := by
  set p : Fin n → ℂ := fun j => tC (Q.v j) with hp
  set a := p i with ha
  set b := p (i + 1) with hb
  have hdC : b - a ≠ 0 := fun h => hd (Erdos634.Draft.LaczFormal.WN.toC.injective (sub_eq_zero.mp h))
  have hXC : tC X ∈ segment ℝ a b := (Erdos634.Draft.LaczFormal.WN.mem_segment_toC _ _ _).mp hX
  rw [segment_eq_image'] at hXC
  obtain ⟨s, ⟨hs0', hs1'⟩, hsX⟩ := hXC
  have hs0 : 0 < s := by
    rcases eq_or_lt_of_le hs0' with h | h
    · exfalso; apply h1; apply Erdos634.Draft.LaczFormal.WN.toC.injective; rw [← hsX, ← h]; simp [ha, hp]
    · exact h
  have hs1 : s < 1 := by
    rcases eq_or_lt_of_le hs1' with h | h
    · exfalso; apply h2; apply Erdos634.Draft.LaczFormal.WN.toC.injective; rw [← hsX, h]; simp [hb, hp]
    · exact h
  have hpt : sidePt a b s 0 = tC X := by
    unfold sidePt; rw [← hsX]; simp [Complex.real_smul]
  have hotherC : ∀ j, j ≠ i → sidePt (p i) (p (i + 1)) s 0 ∉ segment ℝ (p j) (p (j + 1)) := by
    intro j hj hmem
    rw [← ha, ← hb, hpt] at hmem
    exact hother j hj ((Erdos634.Draft.LaczFormal.WN.mem_segment_toC _ _ _).mpr hmem)
  have hjump := wind_jump p i hdC hs0 hs1 hotherC
  set δ : ℝ := ε / (‖b - a‖ + 1) with hδ
  have hδpos : 0 < δ := by positivity
  obtain ⟨t, ⟨hL, hR, hrel⟩, ht⟩ := (hjump.and (Ioo_mem_nhdsGT hδpos)).exists
  have ht0 : 0 < t := ht.1
  refine ⟨Erdos634.Draft.LaczFormal.WN.toC.symm (sidePt a b s t), ?_, ?_, ?_⟩
  · rw [dist_eq_norm, ← LinearIsometryEquiv.norm_map Erdos634.Draft.LaczFormal.WN.toC, map_sub, LinearIsometryEquiv.apply_symm_apply, ← hpt]
    have : sidePt a b s t - sidePt a b s 0 = (t : ℂ) * Complex.I * (b - a) := by unfold sidePt; push_cast; ring
    rw [this, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, Real.norm_of_nonneg ht0.le, mul_one]
    have h3 : t < δ := ht.2
    calc t * ‖b - a‖ ≤ δ * ‖b - a‖ := by gcongr
      _ < ε := by
        rw [hδ, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg (b - a)]
  · rw [Erdos634.Draft.LaczFormal.WN.mem_edgeSetP_iff, LinearIsometryEquiv.apply_symm_apply]; exact hL
  · have hyR : Erdos634.Draft.LaczFormal.WN.toC.symm (sidePt a b s (-t)) ∉ edgeSetP Q.v := by
      rw [Erdos634.Draft.LaczFormal.WN.mem_edgeSetP_iff, LinearIsometryEquiv.apply_symm_apply]; exact hR
    have hyL : Erdos634.Draft.LaczFormal.WN.toC.symm (sidePt a b s t) ∉ edgeSetP Q.v := by
      rw [Erdos634.Draft.LaczFormal.WN.mem_edgeSetP_iff, LinearIsometryEquiv.apply_symm_apply]; exact hL
    have eL : windP Q.v (Erdos634.Draft.LaczFormal.WN.toC.symm (sidePt a b s t)) = wind p (sidePt a b s t) := by
      unfold windP; rw [LinearIsometryEquiv.apply_symm_apply]
    have eR : windP Q.v (Erdos634.Draft.LaczFormal.WN.toC.symm (sidePt a b s (-t))) = wind p (sidePt a b s (-t)) := by
      unfold windP; rw [LinearIsometryEquiv.apply_symm_apply]
    rw [eL]
    have hrel' : wind p (sidePt a b s t) = wind p (sidePt a b s (-t)) + 1 := hrel
    have c1 := hq01 _ hyL
    have c2 := hq01 _ hyR
    rw [eL, hrel'] at c1
    rw [eR] at c2
    rcases c2 with h | h
    · rw [hrel', h]; norm_num
    · rw [h] at c1; norm_num at c1

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.exists_inside_near
