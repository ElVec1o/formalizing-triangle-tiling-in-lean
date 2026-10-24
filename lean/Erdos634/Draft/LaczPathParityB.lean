import Erdos634.Draft.BeesonFanLemma12

/-!
# Beeson 1206.2229v4 Lemma 12, printed path-parity proof: precise statement of what is missing (scoping, definitions only)

NOTE, UNAUDITED.  Credit: Michael Beeson (Lemma 12, Lemma 10), Laczkovich (DCG 48 (2012)), Beeson-Zhang.
Formalization debt, not progress on the /goal outcomes.  NO theorem about these `Prop`s is claimed here.

Step (a) (cyclic fan, "edges at v = tiles at v (+1)") is already in the corpus: `BeesonFanVertex.interior_fan_spokes`,
`side_fan_spokes`, `BeesonFanLemma12.interior_spokes_eq_edgeCnt`.  This file states the residual step (b) as `Prop` definitions.
-/

namespace Erdos634.Draft.LaczPathParityB

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Graph

/-- dual adjacency of a dissection: two distinct tiles share a segment of positive length. -/
def DualAdj {N : ℕ} (D : Dissection N) (i j : Fin N) : Prop :=
  i ≠ j ∧ ∃ P Q : Plane, P ≠ Q ∧ segment ℝ P Q ⊆ (D.tile i).carrier ∩ (D.tile j).carrier

/-- a closed walk in the dual graph, as a list of tiles with consecutive (cyclically) adjacent members. -/
def ClosedDualWalk {N : ℕ} (D : Dissection N) (w : List (Fin N)) : Prop :=
  w ≠ [] ∧ ∀ k : ℕ, (hk : k < w.length) →
    DualAdj D (w.get ⟨k, hk⟩) (w.get ⟨(k + 1) % w.length, Nat.mod_lt _ (by omega)⟩)

/-- the printed conclusion of Lemma 12 (existence of the two-colouring): the dual graph is bipartite. -/
def DualBipartite {N : ℕ} (D : Dissection N) : Prop :=
  ∃ c : Fin N → ZMod 2, ∀ i j, DualAdj D i j → c i ≠ c j

/-- hypothesis (A) of the printed proof, in the form the corpus now provides (`interior_spokes_even`): every interior tiling
vertex has an even number of tiles. -/
def InteriorFansEven {N : ℕ} (D : Dissection N) : Prop :=
  ∀ V : Plane, V ∈ interior D.target.carrier → (∃ i k, (D.tile i).pts k = V) →
    Even (Fintype.card (AtV D V))

/-- MISSING LEMMA P1 (planar fact, "vertex cycles generate"): a closed dual walk has even length provided every interior-vertex
fan cycle does (and no boundary obstruction).  This is the homotopy-invariance step of the printed proof. -/
def VertexCyclesGenerate {N : ℕ} (D : Dissection N) : Prop :=
  InteriorFansEven D → ∀ w, ClosedDualWalk D w → Even w.length

/-- the printed proof's step (B) shape: P1 yields the colouring.  Statement only. -/
def PathParityRoute {N : ℕ} (D : Dissection N) : Prop :=
  VertexCyclesGenerate D → DualBipartite D

end Erdos634.Draft.LaczPathParityB

#print axioms Erdos634.Draft.LaczPathParityB.PathParityRoute
