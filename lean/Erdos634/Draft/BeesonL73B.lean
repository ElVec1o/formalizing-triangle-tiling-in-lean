import Erdos634.Draft.BeesonFan9Bridge

/-!
# Beeson 1206.1974 v7, Corollary 7.3: conditional on `BoundaryAnalogue` and `CornerStep`

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Corollary 7.3), Laczkovich (DCG 48 (2012)), Beeson-Rosu, Zhang, Paliy.
Formalization debt, not progress on the /goal outcomes.

WHAT IS AND IS NOT PROVED.  `cor73` is the FINITE-LOGIC part of the printed proof of Corollary 7.3.  It is NOT unconditional.  It assumes, as named hypotheses:
* `BoundaryAnalogue D c` : if a side of the target carries a `c` edge, the whole side is `c` edges.  NOT in the printed statement: the printed proof gets it from
  Lemma 7.2 applied to segments on the boundary, but Def. 6.1 covers internal segments only (PRINTED_ISSUES.md).  It in turn rests on Lemma 7.2 (i) (`h_i`, unproved) and on a
  boundary version of Lemmas 7.1/7.2.
* `CornerStep D c k` at the two base corners (`k = 0` is `A`, `k = 2` is `C`) : the corner tile has one edge on each of the two sides at the corner and exactly one of them is a
  `c` edge.  This packages the printed sentence "At vertex A there is a single tile, with its beta angle at A [since beta < alpha or alpha is not a rational multiple of pi]; its
  c edge lies on AB or AC", i.e. it contains the hypothesis `beta < alpha` (or alpha irrational) and the tile structure at a corner; NOT derived here.
* There is no real tiling witness for these hypotheses in the corpus (no `LinkC'` witness).
Sides: `0 = AB`, `1 = BC`, `2 = CA` (side `k` joins `target.pts k` and `target.pts (k+1)`); corner `k` lies on sides `k` and `k+2`.
-/

open Erdos634.Geometry Erdos634.Draft.BeesonFan9

namespace Erdos634.Draft.BeesonL73

variable {N : ℕ}

/-- If a side carries a `c` edge, the whole side consists of `c` edges (NOT in the printed Corollary 7.3; see the docstring). -/
def BoundaryAnalogue (D : CongruentDissection N) (c : ℝ) : Prop :=
  ∀ k : Fin 3, (∃ e, OnSide D k e ∧ elen D e = c) → ∀ e, OnSide D k e → elen D e = c

/-- Corner `k`: one tile edge on each of the sides `k` and `k+2`, exactly one of the two being a `c` edge. -/
def CornerStep (D : CongruentDissection N) (c : ℝ) (k : Fin 3) : Prop :=
  ∃ e1 e2, OnSide D k e1 ∧ OnSide D (k + 2) e2 ∧ ((elen D e1 = c ∧ elen D e2 ≠ c) ∨ (elen D e1 ≠ c ∧ elen D e2 = c))

theorem cor73 (D : CongruentDissection N) (c : ℝ) (hB : BoundaryAnalogue D c) (hA : CornerStep D c 0) (hC : CornerStep D c 2) :
    ((∀ e, OnSide D 2 e → elen D e = c) ∧ (∀ e, OnSide D 0 e → elen D e ≠ c) ∧ (∀ e, OnSide D 1 e → elen D e ≠ c)) ∨
    ((∀ e, OnSide D 0 e → elen D e = c) ∧ (∀ e, OnSide D 1 e → elen D e = c) ∧ (∀ e, OnSide D 2 e → elen D e ≠ c)) := by
  obtain ⟨a1, a2, ha1, ha2, hxa⟩ := hA
  obtain ⟨c1, c2, hc1, hc2, hxc⟩ := hC
  have e02 : (0 : Fin 3) + 2 = 2 := by decide
  have e22 : (2 : Fin 3) + 2 = 1 := by decide
  rw [e02] at ha2
  rw [e22] at hc2
  rcases hxa with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- a1 (side 0) is c, a2 (side 2) is not: side 0 all c
    right
    have s0 := hB 0 ⟨a1, ha1, h1⟩
    have s2 : ∀ e, OnSide D 2 e → elen D e ≠ c := by
      intro e he hec
      exact h2 (hB 2 ⟨e, he, hec⟩ a2 ha2)
    refine ⟨s0, ?_, s2⟩
    rcases hxc with ⟨g1, g2⟩ | ⟨g1, g2⟩
    · exact absurd g1 (s2 c1 hc1)
    · exact hB 1 ⟨c2, hc2, g2⟩
  · left
    have s2 := hB 2 ⟨a2, ha2, h2⟩
    have s0 : ∀ e, OnSide D 0 e → elen D e ≠ c := by
      intro e he hec
      exact h1 (hB 0 ⟨e, he, hec⟩ a1 ha1)
    refine ⟨s2, s0, ?_⟩
    have hc1c : elen D c1 = c := s2 c1 hc1
    rcases hxc with ⟨g1, g2⟩ | ⟨g1, g2⟩
    · intro e he hec
      exact g2 (hB 1 ⟨e, he, hec⟩ c2 hc2)
    · exact absurd hc1c g1

end Erdos634.Draft.BeesonL73

#print axioms Erdos634.Draft.BeesonL73.cor73
