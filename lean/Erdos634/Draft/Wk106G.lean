import Erdos634.Draft.Wk106F
import Erdos634.Draft.FBGGaWit

/-!
# Wk106G: checks on `Wk106.lemma91_Ga_empty` (Laczkovich, DCG 48 (2012), Lemma 9.1)

1. Under the hypothesis list of `Wk78.lemma91_printed`, copied binder for binder, the very edge set `RG.GAset` of its clause (i)
   is empty, and the premise of its clause (ii) never holds.  `lemma91_printed_data_is_empty` states clauses (i)-(iii) of the
   printed form (its conclusion is obtained from `Wk78.lemma91_printed` itself) together with `GAset T.C = ∅`.
2. Control: the predicate `GaEdge` is not false by definition.  The four-tile dissection of `FBGGaWit` has a right-angled tile,
   side lengths satisfying `NotComb`, and a `Gamma_a` edge.  Its region is not claimed convex and its corner counts are not
   regular, so it is outside the hypotheses of Lemma 9.1.

Formalization debt only.  NOTE, UNAUDITED.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.CertCoord Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21
  Erdos634.TilePlacement Erdos634.Draft.LaczFormal.RG

namespace Erdos634.Draft.LaczFormal.Wk78

variable {N M : ℕ} [NeZero M]

theorem lemma91_printed_data_is_empty (T : PolyTiling N M) (idx : Fin N → Equiv.Perm (Fin 3))
    (hidxA : ∀ i v, angleAt T.C.model (idx i v) = angleAt (T.C.tile i) v)
    (hregc : ∀ X, cntR T.C idx X 0 = cntR T.C idx X 1)
    (hγ : angleAt T.C.model 2 = Real.pi / 2)
    (hnc : NotComb (slen T.C 0) (slen T.C 1) (slen T.C 2)) :
    ((∀ v : ↥(vtxSet T.C.toRegionDissection),
        ((GAset T.C).filter fun e => e.1 = v).card = ((GAset T.C).filter fun e => e.2 = v).card) ∧
      (∀ X H : Plane, X ∉ interior T.P.carrier → ¬ GaEdge T.C.toRegionDissection (slen T.C 0) X H) ∧
      (∃ i : Fin M, ∃ m : ℕ, 0 < m ∧ T.P.side i = m * slen T.C 0)) ∧
    GAset T.C = ∅ ∧ ∀ X H : Plane, ¬ GaEdge T.C.toRegionDissection (slen T.C 0) X H := by
  have h := Erdos634.Draft.LaczFormal.Wk106.lemma91_Ga_empty T idx hidxA hregc hγ hnc
  refine ⟨lemma91_printed T idx hidxA hregc hγ hnc, ?_, h⟩
  refine Finset.eq_empty_of_forall_notMem fun e he => ?_
  unfold GAset at he
  exact h _ _ (Finset.mem_filter.mp he).2

/-- **Control**: a `Gamma_a` edge does exist in some dissection by right-angled tiles with `NotComb` sides. -/
theorem gaEdge_is_satisfiable :
    ∃ (D : CongruentRegionDissection 4) (X H : Plane),
      NotComb (slen D 0) (slen D 1) (slen D 2) ∧ GaEdge D.toRegionDissection (slen D 0) X H :=
  ⟨FBGGa.D, _, _, FBGGa.notComb, FBGGa.ga_edge⟩

end Erdos634.Draft.LaczFormal.Wk78

#print axioms Erdos634.Draft.LaczFormal.Wk78.lemma91_printed_data_is_empty
#print axioms Erdos634.Draft.LaczFormal.Wk78.gaEdge_is_satisfiable
