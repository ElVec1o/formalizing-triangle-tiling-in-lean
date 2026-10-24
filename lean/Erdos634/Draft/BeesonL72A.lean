import Erdos634.Draft.BeesonSegWalkC
import Erdos634.Draft.BeesonFan9Bridge

/-!
# Beeson 1206.1974 v7, Lemma 7.2: interior-wall version of `side_counts` (length of a wall = `p a + q b + r c`)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.2, "the excess of the number of c edges on one side over the other";
relation `jc = ua + vb`), Beeson-Rosu (2607.23453 v3: `X = pa + qb + rc`), Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

`wall_counts`: for a wall `[X, Y]` of a `CongruentDissection` with model sides `a < b < c` (the hypotheses of `interior_segment_walk`), there is a partition
`part` of the wall by whole tile edges (pairwise meeting in at most a point, as in `interior_segment_walk`) and
`dist X Y = p a + q b + r c` where `p, q, r` are the numbers of edges of `part` of length `a, b, c`.  This is the interior-wall analogue of
`BeesonFan9.side_counts` (which is stated for the sides of the target).  The partition is a partition by edges of `lineChain f c`, i.e. one tile edge per
wall piece (not "all edges of one side": the one-sided union is NOT shown here).
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.Draft.BeesonFan9 Erdos634.BeesonSegWalk

namespace Erdos634.Draft.BeesonL72

variable {N : ℕ}

theorem wall_counts (D : CongruentDissection N) (f : Plane →ₗ[ℝ] ℝ) (c0 : ℝ) (hf : f ≠ 0) {X Y : Plane}
    (hXY : X ≠ Y) (hS : segment ℝ X Y ⊆ {y | f y = c0})
    (hint : openSegment ℝ X Y ⊆ interior D.target.carrier)
    (hwall : ∀ y ∈ openSegment ℝ X Y, ∀ i, y ∉ interior (D.tile i).carrier)
    (hNS : ∀ e ∈ D.toDissection.lineChain f c0, ((D.tile e.1).edge e.2 ∩ segment ℝ X Y).Subsingleton ∨
      (D.tile e.1).edge e.2 ⊆ segment ℝ X Y)
    (hab : dist (D.model.pts 1) (D.model.pts 2) < dist (D.model.pts 0) (D.model.pts 2))
    (hbc : dist (D.model.pts 0) (D.model.pts 2) < dist (D.model.pts 0) (D.model.pts 1)) :
    ∃ part : Finset (Fin N × Fin 3), part ⊆ D.toDissection.lineChain f c0 ∧
      (∀ e ∈ part, (D.tile e.1).edge e.2 ⊆ segment ℝ X Y) ∧
      (∀ e₁ ∈ part, ∀ e₂ ∈ part, e₁ ≠ e₂ →
        ((D.tile e₁.1).edge e₁.2 ∩ (D.tile e₂.1).edge e₂.2).Subsingleton) ∧
      dist X Y = (part.filter (fun e => elen D e = dist (D.model.pts 1) (D.model.pts 2))).card * dist (D.model.pts 1) (D.model.pts 2)
        + (part.filter (fun e => elen D e = dist (D.model.pts 0) (D.model.pts 2))).card * dist (D.model.pts 0) (D.model.pts 2)
        + (part.filter (fun e => elen D e = dist (D.model.pts 0) (D.model.pts 1))).card * dist (D.model.pts 0) (D.model.pts 1) := by
  classical
  obtain ⟨part, hpl, hin, hdis, hsum, -⟩ := interior_segment_walk D.toDissection f c0 hf hXY hS hint hwall hNS
  refine ⟨part, hpl, hin, hdis, ?_⟩
  set a := dist (D.model.pts 1) (D.model.pts 2) with ha
  set b := dist (D.model.pts 0) (D.model.pts 2) with hb
  set c := dist (D.model.pts 0) (D.model.pts 1) with hc
  have hpt : ∀ e ∈ part, elen D e = (if elen D e = a then a else 0) + (if elen D e = b then b else 0) +
      (if elen D e = c then c else 0) := by
    intro e _
    rcases elen_cases D e with h | h | h
    · rw [if_pos h, if_neg (by rw [h]; exact hab.ne), if_neg (by rw [h]; linarith)]; linarith
    · rw [if_neg (by rw [h]; exact hab.ne'), if_pos h, if_neg (by rw [h]; exact hbc.ne)]; linarith
    · rw [if_neg (by rw [h]; linarith), if_neg (by rw [h]; exact hbc.ne'), if_pos h]; linarith
  rw [← hsum]
  show _ = _
  have : ∑ e ∈ part, dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = ∑ e ∈ part, elen D e := rfl
  rw [this, Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

end Erdos634.Draft.BeesonL72

#print axioms Erdos634.Draft.BeesonL72.wall_counts
