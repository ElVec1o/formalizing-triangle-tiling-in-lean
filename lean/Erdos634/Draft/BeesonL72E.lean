import Erdos634.Draft.BeesonL71N

/-!
# Beeson 1206.1974 v7, Definition 6.1: `LinkC'`, the link relation with (iv) in the strengthened reading used by the printed proof of Lemma 7.2

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Def. 6.1 and Lemma 7.2), Laczkovich (DCG 48 (2012)), Beeson-Rosu, Zhang, Paliy.
Formalization debt, not progress on the /goal outcomes.

STATEMENT-FIDELITY QUESTION FOR THE AUTHOR (a reader should check Def. 6.1 (iv)).
PRINTED (iv): "No tile supported by XY on Side 2 has a vertex at Y."
Lean `LinkC` (BeesonL71D): `Supp` = both endpoints of the tile edge lie in the segment XY, so (iv) says: no tile with an edge INSIDE XY on Side 2 has a vertex at Y.
That does not exclude a Side-2 tile whose edge on the line XY sticks out past X.  The printed proof of Lemma 7.2 uses (iv) as:
"Y is an interior point of an edge of the tile on the other side" (printed remark after Def. 6.1: "Y lies on the interior of an edge of a tile on the other side of XY").
`LinkC'` = the body of `LinkC` (same side `sigma`) AND this strengthened clause `PivStrong`: there is a tile on Side 2 whose edge lies on the line XY and has Y in its open interior.  The Lean reading of printed (iv) used for Lemma 7.2 (in-degree) is therefore the STRENGTHENED one; `LinkC` keeps the weaker one.
`linkC'_linkC` : `LinkC' -> LinkC`, so `lemma71_real` applies to every `LinkC'` link; `LinkC` itself is untouched.
-/

open Erdos634.Geometry

namespace Erdos634.Draft.BeesonL71

variable {N : ℕ}

/-- The strengthened (iv): on Side `!σ` some tile has an edge on the line `XY` with `Y` in its open interior. -/
def PivStrong (D : Dissection N) (σ : Bool) (X Y : Plane) : Prop :=
  ∃ i m, OnSide D (!σ) X Y i m ∧ crX X Y ((D.tile i).pts (m + 1)) = 0 ∧ crX X Y ((D.tile i).pts (m + 2)) = 0 ∧
    Y ∈ openSegment ℝ ((D.tile i).pts (m + 1)) ((D.tile i).pts (m + 2))

/-- `LinkC'`: the body of `LinkC` (same `σ`) with the strengthened (iv) `PivStrong` added. -/
def LinkC' (D : Dissection N) (c : ℝ) (X Y : Plane) : Prop :=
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
    (∀ i m, Supp D X Y i m → OnSide D (!σ) X Y i m → ¬ IsVertOf D Y i) ∧
    -- (iv) strengthened (printed proof of Lemma 7.2): Y is interior to an edge of a Side-2 tile on the line XY
    PivStrong D σ X Y


theorem linkC'_linkC {D : Dissection N} {c : ℝ} {X Y : Plane} (h : LinkC' D c X Y) : LinkC D c X Y := by
  obtain ⟨h1, h2, σ, a1, a2, a3, b1, b2, c3, e4, -⟩ := h
  exact ⟨h1, h2, σ, a1, a2, a3, b1, b2, c3, e4⟩

end Erdos634.Draft.BeesonL71

#print axioms Erdos634.Draft.BeesonL71.linkC'_linkC
