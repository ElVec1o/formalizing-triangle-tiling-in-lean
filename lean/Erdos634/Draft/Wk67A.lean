import Mathlib
import Erdos634.Draft.LaczFormal9z6
import Erdos634.Draft.LaczDCG19T4N10
import Erdos634.Draft.Wk45B
import Erdos634.Draft.LaczFormal32e1
import Erdos634.Draft.LaczFormalBZ4b

/-!
# Wk67A: the irregular shapes of a convex polygon form a finite set (DCG 48 (2012), proof of Theorem 3.1 "only if", first step)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, proof of Theorem 3.1: "By [3, Theorem 4], the number of triples (alpha, beta, gamma) such that A has an
irregular tiling with congruent triangles of angles (alpha, beta, gamma) is finite"; [3] = Discrete Comput. Geom. 19 (1998), Theorem 4), Beeson-Zhang (corpus machinery).

PRINTED STEP.  `A` convex polygon.  The set of triples (unordered angle triples) of irregular tilings of `A` by congruent triangles is finite.

LEAN (`irr_shapes_finite`): for `P : ConvPoly M`, the set of shapes (`Laczkovich9z6.shape`, the multiset of the three model angles) of all `PolyTiling N M` of `P`
(any `N`) that are NOT `Regular3` (none of the three printed alternatives `p = q`, `p = r`, `q = r` holds at every point) is finite.
Route: `Wk45A.convLoop P` is a `SimpleLoop` with `loopRegion = P.carrier` (`Wk45B.loopRegion_convLoop`); a congruent tiling is a `SimRD` (`toSimRD`); not-`Regular3` is
`Irregular`; the shape is the image of the ordered triple (angles over pi) under `shapeOfTriple`; DCG 19 Theorem 4 (`LaczFormal4E.thm4_true_vertices`) makes `TriplesR` finite.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal.RG Erdos634.Draft.LaczFormal.Graph Erdos634.TilePlacement
  Erdos634.Laczkovich9z6 Erdos634.Laczkovich9z4 Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E

namespace Erdos634.Draft.Wk67

/-- the multiset of angles (in radians) of an ordered triple of angles over pi -/
noncomputable def shapeOfTriple (v : Fin 3 → ℝ) : Multiset ℝ := Multiset.map (fun l => Real.pi * v l) Finset.univ.val

theorem shape_eq_map {N : ℕ} (C : CongruentRegionDissection N) :
    shape C = Multiset.map (fun l => angleAt C.model l) Finset.univ.val := by
  unfold shape
  have : (Finset.univ : Finset (Fin 3)).val = 0 ::ₘ 1 ::ₘ {2} := by decide
  rw [this]
  simp only [Multiset.map_cons, Multiset.map_singleton]
  rw [Multiset.cons_swap]
  congr 1
  exact Multiset.pair_comm _ _

/-- the shape does not depend on the labelling of the model -/
theorem shape_relabel {N : ℕ} (C : CongruentRegionDissection N) (σ : Equiv.Perm (Fin 3)) :
    shape (relabel C σ) = shape C := by
  rw [shape_eq_map, shape_eq_map]
  have h : ∀ l, angleAt (relabel C σ).model l = angleAt C.model (σ l) := fun l => relabel_angleAt C σ l
  simp only [h]
  have := Multiset.map_univ_val_equiv σ
  conv_rhs => rw [← this]
  rw [Multiset.map_map]
  rfl

theorem shape_eq_triple {N : ℕ} (C : CongruentRegionDissection N) :
    shape C = shapeOfTriple (fun l => angleAt C.model l / Real.pi) := by
  rw [shape_eq_map]
  unfold shapeOfTriple
  refine Multiset.map_congr rfl (fun l _ => ?_)
  have := Real.pi_pos.ne'
  field_simp

/-- a tiling that is not `Regular3` gives an irregular `SimRD` with the matching ordered triple -/
theorem irr_mem_triples {N M : ℕ} [NeZero M] (T : PolyTiling N M) (h : ¬ Regular3 T.C) :
    (fun l => angleAt T.C.model l / Real.pi) ∈ TriplesR (loopRegion (Erdos634.Draft.Wk45A.convLoop T.P)) := by
  obtain ⟨idx, -, hidxA⟩ := exists_idx_both T.C
  refine ⟨N, toSimRD T.C, idx, ?_, hidxA, fun l => rfl, ?_⟩
  · show T.C.region = _
    rw [T.region_eq, Erdos634.Draft.Wk45B.loopRegion_convLoop]
  · intro l l' hne
    by_contra hcon
    push Not at hcon
    apply h
    refine ⟨idx, hidxA, l, l', hne, fun X => ?_⟩
    by_cases hX : X ∈ vtxSet (toSimRD T.C).toRegionDissection
    · exact hcon X hX
    · have e := fun k => cnt_zero_of_notin T.C idx (X := X) hX k
      rw [← cnt_eq_cntR', ← cnt_eq_cntR', e, e]

/-- **Irregular shapes of a convex polygon: a finite set** (printed use of DCG 19 Theorem 4 in the proof of DCG 48 Theorem 3.1). -/
theorem irr_shapes_finite {M : ℕ} [NeZero M] (P : ConvPoly M) :
    {m : Multiset ℝ | ∃ (N : ℕ) (T : PolyTiling N M), T.P = P ∧ ¬ Regular3 T.C ∧ m = shape T.C}.Finite := by
  have hinj : Function.Injective (Erdos634.Draft.Wk45A.convLoop P).v := by
    intro a b h
    exact Erdos634.Draft.LaczFormal.RG.polyV_injective P h
  have hfin := (thm4_true_vertices (Erdos634.Draft.Wk45A.convLoop P) hinj).2.1
  refine (hfin.image shapeOfTriple).subset ?_
  rintro m ⟨N, T, hTP, hirr, rfl⟩
  refine ⟨_, ?_, (shape_eq_triple T.C).symm⟩
  subst hTP
  exact irr_mem_triples T hirr

#print axioms Erdos634.Draft.Wk67.shape_relabel
#print axioms Erdos634.Draft.Wk67.irr_mem_triples
#print axioms Erdos634.Draft.Wk67.irr_shapes_finite

end Erdos634.Draft.Wk67
