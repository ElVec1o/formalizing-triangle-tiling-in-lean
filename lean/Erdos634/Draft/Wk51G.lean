import Erdos634.Draft.Wk51F
import Erdos634.Draft.Wk50F

/-!
# Wk51G: witness for `wind_strip` on the skew L-hexagon

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
* `offset_exists`: for every `H : RedOK B y t m` the hypotheses of `wind_strip` are satisfiable: the union of the edge sets of `A`, `A'` and the `m` trapezoids is compact, hence not the whole plane.
* `lskew_wind_strip`: the instance of `wind_strip` for `Wk49E.lskewA` (reflex vertex, `cl = 0 1 0 1 0 1`) and the `m` of `Wk50.lskew_reduction`, at a point off all the edges.
The identity is not vacuous: its hypothesis set is open, dense (complement of finitely many segments) and non-empty; the negative control for dropping the hypothesis is `Wk51A.SP_antisymm_fails`.
-/

namespace Erdos634.Draft.Wk51

open scoped Classical RealInnerProductSpace Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk48B Erdos634.Draft.Wk49 Erdos634.Draft.Wk50
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)

theorem offset_exists {γ δ : ℝ} {B : PolyA γ δ} {y : Bool} {t : List Bool} {m : ℕ} (H : RedOK B y t m) :
    ∃ z : Plane, z ∉ edgeSetP B.P.v ∧ z ∉ edgeSetP (newVF B m) ∧ ∀ j, j < m → z ∉ edgeSetP (trapB H j).v := by
  have hc : IsCompact (edgeSetP B.P.v ∪ edgeSetP (newVF B m) ∪ ⋃ j : Fin m, edgeSetP (trapB H j).v) :=
    ((isCompact_edgeSetP _).union (isCompact_edgeSetP _)).union (isCompact_iUnion fun j => isCompact_edgeSetP _)
  have hne : (edgeSetP B.P.v ∪ edgeSetP (newVF B m) ∪ ⋃ j : Fin m, edgeSetP (trapB H j).v) ≠ Set.univ := by
    intro h
    have := hc.isBounded
    rw [h] at this
    exact (NormedSpace.unbounded_univ ℝ Plane) this
  obtain ⟨z, hz⟩ : ∃ z, z ∉ (edgeSetP B.P.v ∪ edgeSetP (newVF B m) ∪ ⋃ j : Fin m, edgeSetP (trapB H j).v) := by
    by_contra hh
    push_neg at hh
    exact hne (Set.eq_univ_of_forall hh)
  refine ⟨z, fun h => hz (Or.inl (Or.inl h)), fun h => hz (Or.inl (Or.inr h)), fun j hj h => hz (Or.inr ?_)⟩
  exact Set.mem_iUnion.mpr ⟨⟨j, hj⟩, h⟩

/-- the instance of `wind_strip` on the skew L-hexagon -/
theorem lskew_wind_strip : ∃ m, ∃ H : RedOK Wk49.lskewA false [true, false, true] m, 1 ≤ m ∧ ∃ z : Plane,
    windP Wk49.lskewA.P.v z = windP (newVF Wk49.lskewA m) z + ∑ j ∈ Finset.range m, windP (trapB H j).v z := by
  obtain ⟨m, hm, H, -⟩ := lskew_reduction
  obtain ⟨z, h1, h2, h3⟩ := offset_exists H
  exact ⟨m, H, hm, z, wind_strip H h1 h2 h3⟩

end Erdos634.Draft.Wk51
