import Erdos634.Draft.BeesonFan7Labels

/-!
# Beeson 1206.1974 v7, Definition 6.1: the link relation of `Gamma_c` on a real `Dissection` (chunk D, definitions only)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Sect. 6, Definition 6.1, Laczkovich's graphs), Laczkovich (DCG 48 (2012)),
Beeson-Rosu, Zhang, Paliy.  Formalization debt, not progress on the /goal outcomes.

Printed text (v7, p. 10-11): an *internal segment* joins two vertices of the tiling, lies in the union of the boundaries of the tiles and in
the interior of `ABC` except possibly for its endpoints; `XY` is *left-maximal* if it cannot be extended past `X` to a longer internal segment;
a tile is *supported* by `XY` if one of its edges lies on `XY`.  A link `XY` of `Gamma_a` (and `Gamma_b`, `Gamma_c` "similarly"):
(i) `XY` is left-maximal internal with all `a` edges on one side (Side 1) [i.e. the endpoints are vertices of tiles supported by `XY` on Side 1
and all tiles supported by `XY` on Side 1 have their `a` edge on `XY`]; (ii) on Side 2 the first tile (the one with a vertex at `X`) does not
have its `a` edge on `XY`; (iii) at `Y` there is another tile supported by `XY` on Side 1 with a vertex at `Y` that does not have its `a`
edge on Side 1; (iv) no tile supported by `XY` on Side 2 has a vertex at `Y`.

Lean reading of printed (iii), two wordings: PRINTED = "another tile supported by XY on Side 1 with a vertex at Y that does not have its a edge on Side 1" (self-contradictory read literally); EARLIER Lean draft = an edge on the line XY with endpoint Y whose other endpoint is outside the segment XY (wrongly also allowed an edge overlapping XY on the X side); CURRENT Lean = such an edge with other endpoint `Y + t (Y - X)`, `t > 0`, not a c edge.

Readings fixed here (printed gaps recorded in PRINTED_ISSUES.md): a "`c` edge" is an edge of length `c` (parameter).  (iii) is read through the
printed Remark ("there is another tile past `Y` whose `a` side is not on `XY`"): a tile on Side 1 with an edge on the line `XY` having `Y` as an
endpoint and extending beyond `Y` on the continuation ray `Y + t (Y - X)`, `t > 0`, that edge not a `c` edge.  (ii): there is a tile supported by `XY` on Side 2 with a vertex at `X`, and every such
tile has its supported edge not `c`.  Sides are the sign of the cross product of `Y - X` with the tile's vertex off the line.
-/

namespace Erdos634.Draft.BeesonL71

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Graph

variable {N : ℕ}

/-- Cross product of `Y - X` and `Z - X`. -/
noncomputable def crX (X Y Z : Plane) : ℝ := crs (toV2 (Y - X)) (toV2 (Z - X))

/-- `X` is a vertex of the tiling. -/
def IsVert (D : Dissection N) (X : Plane) : Prop := ∃ i k, (D.tile i).pts k = X

/-- `X` is a vertex of tile `i`. -/
def IsVertOf (D : Dissection N) (X : Plane) (i : Fin N) : Prop := ∃ k, (D.tile i).pts k = X

/-- Printed "internal segment": joins two vertices, is contained in the union of the tile boundaries, and its open part lies in the interior of the target. -/
def InternalSeg (D : Dissection N) (X Y : Plane) : Prop :=
  X ≠ Y ∧ IsVert D X ∧ IsVert D Y ∧ (∀ P ∈ segment ℝ X Y, ∃ i, P ∈ frontier (D.tile i).carrier) ∧
    openSegment ℝ X Y ⊆ interior D.target.carrier

/-- Printed "left-maximal": cannot be extended past `X` to a longer internal segment. -/
def LeftMax (D : Dissection N) (X Y : Plane) : Prop :=
  ¬ ∃ U, InternalSeg D U Y ∧ X ∈ openSegment ℝ U Y

/-- Edge `m` of tile `i` (the edge opposite vertex `m`) lies on the segment `XY`. -/
def Supp (D : Dissection N) (X Y : Plane) (i : Fin N) (m : Fin 3) : Prop :=
  (D.tile i).pts (m + 1) ∈ segment ℝ X Y ∧ (D.tile i).pts (m + 2) ∈ segment ℝ X Y

/-- The tile `i`, supported along edge `m`, lies on Side `σ` of `XY` (`true`: cross product positive, `false`: negative). -/
def OnSide (D : Dissection N) (σ : Bool) (X Y : Plane) (i : Fin N) (m : Fin 3) : Prop :=
  if σ then 0 < crX X Y ((D.tile i).pts m) else crX X Y ((D.tile i).pts m) < 0

/-- Edge `m` of tile `i` is a `c` edge (has length `c`). -/
def CEdge (D : Dissection N) (c : ℝ) (i : Fin N) (m : Fin 3) : Prop :=
  dist ((D.tile i).pts (m + 1)) ((D.tile i).pts (m + 2)) = c

/-- **Link of `Gamma_c`** (Beeson Definition 6.1, for `c` edges of length `c`): the segment `XY` with Side 1 `σ` and Side 2 `!σ`. -/
def LinkC (D : Dissection N) (c : ℝ) (X Y : Plane) : Prop :=
  InternalSeg D X Y ∧ LeftMax D X Y ∧ ∃ σ : Bool,
    -- (i) endpoints are vertices of tiles supported on Side 1, and every tile supported on Side 1 has its supported edge a `c` edge
    (∃ i m, Supp D X Y i m ∧ OnSide D σ X Y i m ∧ ((D.tile i).pts (m + 1) = X ∨ (D.tile i).pts (m + 2) = X)) ∧
    (∃ i m, Supp D X Y i m ∧ OnSide D σ X Y i m ∧ ((D.tile i).pts (m + 1) = Y ∨ (D.tile i).pts (m + 2) = Y)) ∧
    (∀ i m, Supp D X Y i m → OnSide D σ X Y i m → CEdge D c i m) ∧
    -- (ii) Side 2: a tile supported by XY with a vertex at X exists, and none of them has its supported edge a `c` edge
    (∃ i m, Supp D X Y i m ∧ OnSide D (!σ) X Y i m ∧ IsVertOf D X i) ∧
    (∀ i m, Supp D X Y i m → OnSide D (!σ) X Y i m → IsVertOf D X i → ¬ CEdge D c i m) ∧
    -- (iii) Side 1: a tile edge on the line XY with endpoint Y, extending beyond Y, not a `c` edge
    (∃ i m, OnSide D σ X Y i m ∧ ¬ CEdge D c i m ∧
      (((D.tile i).pts (m + 1) = Y ∧ ∃ t : ℝ, 0 < t ∧ (D.tile i).pts (m + 2) = Y + t • (Y - X)) ∨
       ((D.tile i).pts (m + 2) = Y ∧ ∃ t : ℝ, 0 < t ∧ (D.tile i).pts (m + 1) = Y + t • (Y - X)))) ∧
    -- (iv) no tile supported by XY on Side 2 has a vertex at Y
    (∀ i m, Supp D X Y i m → OnSide D (!σ) X Y i m → ¬ IsVertOf D Y i)

end Erdos634.Draft.BeesonL71
