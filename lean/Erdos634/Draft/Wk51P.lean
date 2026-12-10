import Erdos634.Draft.Wk51Oa

/-!
# Wk51P: region identity and transfer of `TrapDec` (DCG 19 Lemma 7, atom R6)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
`Reg f = closure {z off the edges of f, windP f z != 0}` (so `loopRegion P = Reg P.v` by definition).  For the reduction `H : RedOK B y t m` (`N = M + 3`, `SmallOK B m M`) with `A = B`
and `A' = newVF B m`, under the hypotheses `W01 A` (winding numbers in `{0,1}`: `A` simple and counterclockwise) and `W01 A'` (the same for the reduced polygon, i.e. `A'` simple and counterclockwise):
* `Reg_eq`: `Reg A = Reg A' ∪ Strip H` (the print: "`A` is the union of `A'` and the trapezoids");
* `Reg_disjoint`: `interior (Reg A')` and `interior (Strip H)` are disjoint;
* `transfer`: `TrapDec gamma delta (Reg A') k → TrapDec gamma delta (Reg A) (k + m)` (with `Wk48A.TrapDec.union'` and `strip_dec`).
The argument uses only: the winding identity `wind_strip` off the (finitely many) edges `G`, density of the complement of `G` (`region_sub_closure_generic`), `W01` of `A`, `A'` and the convex trapezoids,
and `Tin_sub_Ω`: `Tin H j` is inside `{windP A != 0}` (`windP_Tin_one`, `Tin_notin_E`), the clearance.
-/

namespace Erdos634.Draft.Wk51

open scoped Classical RealInnerProductSpace Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk48B Erdos634.Draft.Wk49 Erdos634.Draft.Wk50
open Erdos634.Draft.Wk25W01Aux (W01)
open Erdos634.Draft.Wk38 (TrapDec)
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)

/-- the closure of the set of points off `f` with non-zero winding number (`loopRegion`) -/
def Reg {n : ℕ} [NeZero n] (f : Fin n → Plane) : Set Plane := closure {z | z ∉ edgeSetP f ∧ windP f z ≠ 0}

theorem interior_iUnion_fin {ι : Type*} (s : Finset ι) (E : ι → Set Plane) (hc : ∀ i, IsClosed (E i)) (he : ∀ i, interior (E i) = ∅) :
    interior (⋃ i ∈ s, E i) = ∅ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.set_biUnion_insert]
    rw [interior_union_isClosed_of_interior_empty (hc i) ih]
    exact he i

section
variable {γ δ : ℝ} {B : PolyA γ δ} {y : Bool} {t : List Bool} {m : ℕ}

/-- the finitely many edges involved -/
def Gset (H : RedOK B y t m) : Set Plane :=
  edgeSetP B.P.v ∪ edgeSetP (newVF B m) ∪ ⋃ j : Fin m, edgeSetP (trapB H j).v

theorem interior_Gset (H : RedOK B y t m) : interior (Gset H) = ∅ := by
  unfold Gset
  have h1 : IsClosed (edgeSetP B.P.v ∪ edgeSetP (newVF B m)) := ((isCompact_edgeSetP _).isClosed).union (isCompact_edgeSetP _).isClosed
  have h2 : interior (edgeSetP B.P.v ∪ edgeSetP (newVF B m)) = ∅ :=
    interior_union_closed (isCompact_edgeSetP _).isClosed (interior_edgeSetP _) (interior_edgeSetP _)
  have h3 : interior (⋃ j : Fin m, edgeSetP (trapB H j).v) = ∅ := by
    have := interior_iUnion_fin (Finset.univ : Finset (Fin m)) (fun j => edgeSetP (trapB H j).v)
      (fun j => (isCompact_edgeSetP _).isClosed) (fun j => interior_edgeSetP _)
    simpa using this
  exact interior_union_closed h1 h2 h3

theorem notin_Gset {H : RedOK B y t m} {z : Plane} (hz : z ∉ Gset H) :
    z ∉ edgeSetP B.P.v ∧ z ∉ edgeSetP (newVF B m) ∧ ∀ j, j < m → z ∉ edgeSetP (trapB H j).v :=
  ⟨fun h => hz (Or.inl (Or.inl h)), fun h => hz (Or.inl (Or.inr h)),
    fun j hj h => hz (Or.inr (Set.mem_iUnion.mpr ⟨⟨j, hj⟩, h⟩))⟩

theorem W01_trap (H : RedOK B y t m) (j : ℕ) : W01 (trapB H j).v :=
  Erdos634.Draft.Wk25ShoeW01.W01_of_shoe_pos (trapB H j).three_le (Erdos634.Draft.Wk45A.convLoop (trapB H j))
    (Erdos634.Draft.Wk50.conv_inj (trapB H j)) (Erdos634.Draft.Wk45A.shoe_pos (trapB H j))

theorem windP_trap_inside (H : RedOK B y t m) (j : ℕ) {z : Plane} (hc : z ∈ Tcar H j) (hz : z ∉ edgeSetP (trapB H j).v) :
    windP (trapB H j).v z = 1 := by
  have hreg : z ∈ loopRegion (Erdos634.Draft.Wk45A.convLoop (trapB H j)) := by
    rw [Erdos634.Draft.Wk45B.loopRegion_convLoop]; exact hc
  have hne : windP (trapB H j).v z ≠ 0 := fun h0 =>
    Erdos634.Laczkovich.L1990NC3.not_mem_loopRegion_of_wind_zero (Erdos634.Draft.Wk45A.convLoop (trapB H j)) hz h0 hreg
  rcases W01_trap H j z hz with h | h
  · exact absurd h hne
  · exact h

theorem windP_trap_outside (H : RedOK B y t m) (j : ℕ) {z : Plane} (hz : z ∉ Tcar H j) : windP (trapB H j).v z = 0 :=
  Erdos634.Draft.Wk45B.windP_out (trapB H j) z hz

theorem Tin_sub_Omega (H : RedOK B y t m) {M : ℕ} (hN : B.N = M + 3) (hS : SmallOK B m M) {j : ℕ} (hj : j < m) :
    Tin H j ⊆ {z | z ∉ edgeSetP B.P.v ∧ windP B.P.v z ≠ 0} := by
  intro z hz
  exact ⟨Tin_notin_E H hN hS hj hz, by rw [windP_Tin_one H hN hS hj hz]; norm_num⟩

theorem isClosed_Strip (H : RedOK B y t m) : IsClosed (Strip H) := by
  unfold Strip
  exact Set.Finite.isClosed_biUnion (Finset.finite_toSet _) (fun j _ => Erdos634.Draft.Wk42B.carrier_closed (trapB H j))

theorem Reg_eq (H : RedOK B y t m) {M : ℕ} (hN : B.N = M + 3) (hS : SmallOK B m M) (hWA : W01 B.P.v) (hWA' : W01 (newVF B m)) :
    Reg B.P.v = Reg (newVF B m) ∪ Strip H := by
  have hsum : ∀ z, z ∉ Gset H → windP B.P.v z = windP (newVF B m) z + ∑ j ∈ Finset.range m, windP (trapB H j).v z := fun z hz =>
    wind_strip H (notin_Gset hz).1 (notin_Gset hz).2.1 (notin_Gset hz).2.2
  have hnn : ∀ z, z ∉ Gset H → ∀ j ∈ Finset.range m, 0 ≤ windP (trapB H j).v z := by
    intro z hz j hj
    have hj' := Finset.mem_range.mp hj
    rcases W01_trap H j z ((notin_Gset hz).2.2 j hj') with h | h <;> rw [h] <;> norm_num
  apply Set.Subset.antisymm
  · -- Reg A ⊆ Reg A' ∪ Strip
    apply closure_minimal _ ((isClosed_closure).union (isClosed_Strip H))
    intro z hz
    have hzc : z ∈ closure ({z | z ∉ edgeSetP B.P.v ∧ windP B.P.v z ≠ 0} \ Gset H) :=
      region_sub_closure_generic (isOpen_wregion B.P.v) (interior_Gset H) hz
    refine closure_minimal ?_ ((isClosed_closure).union (isClosed_Strip H)) hzc
    rintro w ⟨⟨hwA, hw1⟩, hwG⟩
    have hs := hsum w hwG
    by_cases hall : ∀ j ∈ Finset.range m, windP (trapB H j).v w = 0
    · left
      apply subset_closure
      refine ⟨(notin_Gset hwG).2.1, ?_⟩
      rw [Finset.sum_eq_zero hall, add_zero] at hs
      rw [← hs]; exact hw1
    · right
      push Not at hall
      obtain ⟨j, hj, hne⟩ := hall
      have hj' := Finset.mem_range.mp hj
      have : w ∈ Tcar H j := by
        by_contra hc
        exact hne (windP_trap_outside H j hc)
      exact Set.mem_iUnion₂.mpr ⟨j, hj, this⟩
  · -- Reg A' ∪ Strip ⊆ Reg A
    apply Set.union_subset
    · apply closure_minimal _ isClosed_closure
      intro z hz
      have hzc : z ∈ closure ({z | z ∉ edgeSetP (newVF B m) ∧ windP (newVF B m) z ≠ 0} \ Gset H) :=
        region_sub_closure_generic (isOpen_wregion (newVF B m)) (interior_Gset H) hz
      refine closure_mono ?_ hzc
      rintro w ⟨⟨hwA', hw1⟩, hwG⟩
      refine ⟨(notin_Gset hwG).1, ?_⟩
      have hs := hsum w hwG
      have h1 : windP (newVF B m) w = 1 := by
        rcases hWA' w hwA' with h | h
        · exact absurd h hw1
        · exact h
      have h2 : 0 ≤ ∑ j ∈ Finset.range m, windP (trapB H j).v w := Finset.sum_nonneg (hnn w hwG)
      rw [hs, h1]; linarith
    · intro z hz
      obtain ⟨j, hj, hzj⟩ := Set.mem_iUnion₂.mp hz
      have hj' := Finset.mem_range.mp hj
      exact closure_mono (Tin_sub_Omega H hN hS hj') (Tcar_sub_closure_Tin H j hzj)

theorem Reg_disjoint (H : RedOK B y t m) {M : ℕ} (hN : B.N = M + 3) (hS : SmallOK B m M) (hWA : W01 B.P.v) (hWA' : W01 (newVF B m)) :
    Disjoint (interior (Reg (newVF B m))) (interior (Strip H)) := by
  rw [Set.disjoint_left]
  intro w0 h1 h2
  set U : Set Plane := interior (Reg (newVF B m)) ∩ interior (Strip H) with hU
  have hUo : IsOpen U := isOpen_interior.inter isOpen_interior
  have hw0 : w0 ∈ U := ⟨h1, h2⟩
  have hcl : w0 ∈ closure {z | z ∉ edgeSetP (newVF B m) ∧ windP (newVF B m) z ≠ 0} := interior_subset h1
  obtain ⟨w1, hw1U, hw1Ω⟩ := mem_closure_iff.mp hcl U hUo hw0
  set V : Set Plane := U ∩ {z | z ∉ edgeSetP (newVF B m) ∧ windP (newVF B m) z ≠ 0} with hV
  have hVo : IsOpen V := hUo.inter (isOpen_wregion _)
  have hVne : V.Nonempty := ⟨w1, hw1U, hw1Ω⟩
  have hVG : ¬ V ⊆ Gset H := by
    intro hsub
    have : V ⊆ interior (Gset H) := interior_maximal hsub hVo
    rw [interior_Gset] at this
    exact Set.eq_empty_iff_forall_notMem.mp (Set.subset_empty_iff.mp this) _ hVne.choose_spec |> fun h => h
  obtain ⟨w, hwV, hwG⟩ := Set.not_subset.mp hVG
  obtain ⟨⟨_, hwStrip⟩, hwA', hw0'⟩ := hwV
  have hwS : w ∈ Strip H := interior_subset hwStrip
  obtain ⟨j, hj, hwj⟩ := Set.mem_iUnion₂.mp hwS
  have hj' := Finset.mem_range.mp hj
  have hs := wind_strip H (notin_Gset hwG).1 (notin_Gset hwG).2.1 (notin_Gset hwG).2.2
  have hT1 : windP (trapB H j).v w = 1 := windP_trap_inside H j hwj ((notin_Gset hwG).2.2 j hj')
  have hnn : ∀ i ∈ Finset.range m, 0 ≤ windP (trapB H i).v w := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rcases W01_trap H i w ((notin_Gset hwG).2.2 i hi') with h | h <;> rw [h] <;> norm_num
  have hA'1 : windP (newVF B m) w = 1 := by
    rcases hWA' w hwA' with h | h
    · exact absurd h hw0'
    · exact h
  have hsplit : ∑ i ∈ Finset.range m, windP (trapB H i).v w ≥ windP (trapB H j).v w :=
    Finset.single_le_sum hnn hj
  have hA : windP B.P.v w ≥ 2 := by rw [hs, hA'1]; linarith
  rcases hWA w (notin_Gset hwG).1 with h | h <;> linarith

theorem transfer (H : RedOK B y t m) {M : ℕ} (hN : B.N = M + 3) (hS : SmallOK B m M) (hWA : W01 B.P.v) (hWA' : W01 (newVF B m)) {k : ℕ}
    (hk : TrapDec γ δ (Reg (newVF B m)) k) : TrapDec γ δ (Reg B.P.v) (k + m) := by
  rw [Reg_eq H hN hS hWA hWA']
  exact TrapDec.union' hk (strip_dec H) (Reg_disjoint H hN hS hWA hWA')

end

end Erdos634.Draft.Wk51
