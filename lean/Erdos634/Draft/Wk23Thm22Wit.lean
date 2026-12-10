import Erdos634.Draft.LaczFormal9z4Wit

/-!
# Wk23: Laczkovich DCG 48 (2012), Theorem 2.2, both readings of "similar"

NOTE, UNAUDITED beyond the build.  Formalization debt, not /goal progress.  Credit: Laczkovich (DCG 48 (2012), Thm 2.2), Beeson, Beeson-Zhang.

(a) Non-emptiness of `RegPoly` already exists: `Laczkovich9z4Wit.regPoly_hex/_oct/_oct204` (IsoWitM octagon, GenWit 204-tile octagon, hexagon) and
`thm22_nonvacuous` (K nonempty).  Re-exported here as `regPoly_nonempty` and `thm22_pres_nonvacuous`.
(b) The Lean `thm22` uses `SimSet` (any distance-scaling map, reflections allowed).  Here:
* `SimPres A B`: `B = simMap c s t0 t1 '' A` with `c^2 + s^2 > 0` (orientation-preserving similarity, complex-linear map).
* `rebuildPres`: the proof body of `Laczkovich9z3.rebuild` (copied verbatim, the original is not edited) with the stronger conclusion `SimPres`.
* `thm22_pres`: countable `K` with every `RegPoly` `SimPres`-similar to a member (the STRONG reading: classes up to orientation-preserving similarity).
* `thm22_refl`: the reflection reading (`SimSet`) follows (`simPres_simSet`), same statement as `Laczkovich9z4.thm22`.
Both readings are therefore proved, with the same K.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.TilePlacement Erdos634.Draft.LaczFormal.Thm21 Erdos634.Laczkovich9z3 Erdos634.Laczkovich9z4

namespace Erdos634.Draft.Wk23Thm22Wit

section rebuildP
variable {M : ℕ} [NeZero M]

/-- orientation-preserving similarity of point sets -/
def SimPres (A B : Set Plane) : Prop := ∃ c s t0 t1 : ℝ, 0 < c ^ 2 + s ^ 2 ∧ (simMap c s t0 t1) '' A = B

theorem simPres_simSet {A B : Set Plane} (h : SimPres A B) : SimSet A B := by
  obtain ⟨c, s, t0, t1, hD, hB⟩ := h
  exact ⟨_, _, simMap_isSim hD t0 t1, hB⟩

theorem rebuildPres (P Q : ConvPoly M) (hrat : ∀ i, P.side i * Q.side 0 = Q.side i * P.side 0)
    (hang : ∀ i, P.angle i = Q.angle i) : SimPres P.carrier Q.carrier := by
  have h3 := P.three_le
  have hP0 : 0 < P.side 0 := side_pos P 0
  have hQ0 : 0 < Q.side 0 := side_pos Q 0
  have hAeq : E0 P 0 ^ 2 + E1 P 0 ^ 2 = P.side 0 ^ 2 := (side_sq P 0).symm
  have hApos : 0 < E0 P 0 ^ 2 + E1 P 0 ^ 2 := by rw [hAeq]; positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (E0 Q 0 * E0 P 0 + E1 Q 0 * E1 P 0) / (E0 P 0 ^ 2 + E1 P 0 ^ 2) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (E1 Q 0 * E0 P 0 - E0 Q 0 * E1 P 0) / (E0 P 0 ^ 2 + E1 P 0 ^ 2) := ⟨_, rfl⟩
  have hne : E0 P 0 ^ 2 + E1 P 0 ^ 2 ≠ 0 := hApos.ne'
  have hA0 : c * E0 P 0 - s * E1 P 0 = E0 Q 0 := by rw [hc, hs]; field_simp; ring
  have hA1 : s * E0 P 0 + c * E1 P 0 = E1 Q 0 := by rw [hc, hs]; field_simp; ring
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = Q.side 0 / P.side 0 := ⟨_, rfl⟩
  have hQ : ∀ k, Q.side k = P.side k * ρ := by
    intro k; rw [hρdef]; have := hrat k; field_simp; linarith
  have hρ : ρ ^ 2 = c ^ 2 + s ^ 2 := by
    have e : c ^ 2 + s ^ 2 = (E0 Q 0 ^ 2 + E1 Q 0 ^ 2) / (E0 P 0 ^ 2 + E1 P 0 ^ 2) := by
      rw [hc, hs]; field_simp; ring
    rw [e, ← side_sq Q 0, hAeq, hρdef, div_pow]
  have hρpos : 0 < ρ := by rw [hρdef]; positivity
  have hDpos : 0 < c ^ 2 + s ^ 2 := by rw [← hρ]; positivity
  have hE : ∀ j : Fin M, c * E0 P j - s * E1 P j = E0 Q j ∧ s * E0 P j + c * E1 P j = E1 Q j := by
    refine fin_ind h3 (fun j => c * E0 P j - s * E1 P j = E0 Q j ∧ s * E0 P j + c * E1 P j = E1 Q j) ⟨hA0, hA1⟩ ?_
    intro j hj
    exact step_geom P Q hang ρ hQ hρ hDpos j hj.1 hj.2
  have hv : ∀ j, simMap c s (Q.v 0 0 - (c * P.v 0 0 - s * P.v 0 1)) (Q.v 0 1 - (s * P.v 0 0 + c * P.v 0 1)) (P.v j) = Q.v j := by
    refine fin_ind h3 _ ?_ ?_
    · ext k; fin_cases k
      · simp [simMap_0]
      · simp [simMap_1]
    · intro j hj
      have h0 := congrArg (fun x : Plane => x 0) hj
      have h1 := congrArg (fun x : Plane => x 1) hj
      simp only [simMap_0, simMap_1] at h0 h1
      have e := hE j
      unfold E0 E1 at e
      have c0 : simMap c s (Q.v 0 0 - (c * P.v 0 0 - s * P.v 0 1)) (Q.v 0 1 - (s * P.v 0 0 + c * P.v 0 1)) (P.v (j + 1)) 0 = Q.v (j + 1) 0 := by
        rw [simMap_0]; linarith [e.1, h0]
      have c1 : simMap c s (Q.v 0 0 - (c * P.v 0 0 - s * P.v 0 1)) (Q.v 0 1 - (s * P.v 0 0 + c * P.v 0 1)) (P.v (j + 1)) 1 = Q.v (j + 1) 1 := by
        rw [simMap_1]; linarith [e.2, h1]
      ext k; fin_cases k
      · exact c0
      · exact c1
  exact ⟨_, _, _, _, hDpos, sim_image P Q hDpos hv⟩

end rebuildP

theorem sim_of_dat_pres (R R' : RegPoly) (h : dat R = dat R') : SimPres R.P.carrier R'.P.carrier := by
  have hlen : R.M = R'.M := by
    have := congrArg (fun d : List ℚ × List ℝ => d.1.length) h
    simpa [dat] using this
  have h1 : List.ofFn (ratioF R) = List.ofFn (ratioF R') := congrArg Prod.fst h
  have h2 : List.ofFn (fun i : Fin R.M => R.P.angle i) = List.ofFn (fun i : Fin R'.M => R'.P.angle i) := congrArg Prod.snd h
  obtain ⟨M, P, hnp, ht⟩ := R
  obtain ⟨M', Q, hnq, htq⟩ := R'
  simp only at hlen
  subst hlen
  have hrat := List.ofFn_injective h1
  have hang := List.ofFn_injective h2
  refine rebuildPres P Q (fun i => ?_) (fun i => congrFun hang i)
  have a := ratioF_spec ⟨M, P, hnp, ht⟩ i
  have b := ratioF_spec ⟨M, Q, hnq, htq⟩ i
  have c := congrFun hrat i
  simp only at a b
  rw [a, b, c]; ring

/-- **Theorem 2.2, strong reading**: classes up to orientation-preserving similarity are countable. -/
theorem thm22_pres : ∃ K : Set RegPoly, K.Countable ∧ ∀ R : RegPoly, ∃ R' ∈ K, SimPres R.P.carrier R'.P.carrier := by
  have hsub : Set.range dat ⊆ Set.range (fun p : List ℚ × List ↥{x : ℝ | Theta x} => (p.1, p.2.map Subtype.val)) := by
    rintro _ ⟨R, rfl⟩
    refine ⟨(List.ofFn (ratioF R), List.ofFn (fun i : Fin R.M => (⟨R.P.angle i, (regpoly_good R).2 i⟩ : ↥{x : ℝ | Theta x}))), ?_⟩
    simp [dat, List.map_ofFn]
    rfl
  haveI hcT : Countable ↥{x : ℝ | Theta x} := theta_countable.to_subtype
  have hcnt : (Set.range dat).Countable := (Set.countable_range _).mono hsub
  haveI : Countable (Set.range dat) := hcnt.to_subtype
  refine ⟨Set.range (fun v : Set.range dat => Classical.choose v.2), Set.countable_range _, fun R => ?_⟩
  let v : Set.range dat := ⟨dat R, R, rfl⟩
  refine ⟨Classical.choose v.2, ⟨v, rfl⟩, ?_⟩
  exact sim_of_dat_pres R _ (Classical.choose_spec v.2).symm

/-- **Theorem 2.2, weak reading** (similarity with reflections, the statement of `Laczkovich9z4.thm22`), as a corollary. -/
theorem thm22_refl : ∃ K : Set RegPoly, K.Countable ∧ ∀ R : RegPoly, ∃ R' ∈ K, SimSet R.P.carrier R'.P.carrier := by
  obtain ⟨K, hK, h⟩ := thm22_pres
  exact ⟨K, hK, fun R => by obtain ⟨R', h1, h2⟩ := h R; exact ⟨R', h1, simPres_simSet h2⟩⟩

theorem regPoly_nonempty : Nonempty RegPoly := Erdos634.Laczkovich9z4Wit.regPoly_oct

/-- both readings are non-vacuous: K is nonempty (it must contain a similar copy of any witness polygon). -/
theorem thm22_pres_nonvacuous : ∃ K : Set RegPoly, K.Countable ∧ K.Nonempty ∧ ∀ R : RegPoly, ∃ R' ∈ K, SimPres R.P.carrier R'.P.carrier := by
  obtain ⟨K, hK, hall⟩ := thm22_pres
  obtain ⟨R⟩ := regPoly_nonempty
  obtain ⟨R', hR', -⟩ := hall R
  exact ⟨K, hK, ⟨R', hR'⟩, hall⟩

theorem simPres_refl (A : Set Plane) : SimPres A A := by
  have hid : ∀ x : Plane, simMap 1 0 0 0 x = x := by
    intro x; ext k; fin_cases k <;> simp
  exact ⟨1, 0, 0, 0, by norm_num, by simp [hid]⟩

end Erdos634.Draft.Wk23Thm22Wit

#print axioms Erdos634.Draft.Wk23Thm22Wit.rebuildPres
#print axioms Erdos634.Draft.Wk23Thm22Wit.thm22_pres
#print axioms Erdos634.Draft.Wk23Thm22Wit.thm22_refl
#print axioms Erdos634.Draft.Wk23Thm22Wit.thm22_pres_nonvacuous
#print axioms Erdos634.Draft.Wk23Thm22Wit.regPoly_nonempty
