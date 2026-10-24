import Erdos634.Draft.BeesonL77E
import Erdos634.Draft.BeesonSegWalkC

/-!
# Beeson 1206.1974 v7, Lemma 7.2 (i): the relation argument on a wall, conditional skeleton (`wall_relation_contra`)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.2 (i): "R is not a vertex of a tile on the other side of QR, since that would give rise to a relation jc = ua + vb"),
Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

For a wall `[X, Y]` with the `interior_segment_walk` hypotheses for `f` (near chain `lineChain f c0`) and for `-f` (far chain `lineChain (-f) (-c0)`), and `NoRelation D`:
it is impossible that BOTH
 (Hnear) every near-chain edge lying in `[X, Y]` is a `c` edge, and
 (Hfar)  every partition of the wall by far-chain edges contains a non-`c` edge.
Proof: two partitions (`interior_segment_walk` for `f` and for `-f`), `relation_of_two_partitions`.
STILL OPEN (not proved here): the `hNS` hypotheses for both chains (via `hNS_or_straddle`: either they hold or the strengthened (iv) holds at `X` or `Y`), and `Hnear`, `Hfar` for the
wall `QR` of Lemma 7.2 (i) (`Hnear` from the maximal choice of `R`; `Hfar` from `fan_same_start/end` identifying the far partition's first edge with the non-`c` edge at `Q`).
-/

open Erdos634.Geometry Erdos634.Draft.BeesonFan9 Erdos634.BeesonSegWalk Erdos634.EdgeWordConversion

namespace Erdos634.Draft.BeesonL77

variable {N : ℕ}

theorem wall_relation_contra (D : CongruentDissection N) (hno : NoRelation D) (f : Plane →ₗ[ℝ] ℝ) (c0 : ℝ) (hf : f ≠ 0)
    {X Y : Plane} (hXY : X ≠ Y) (hS : segment ℝ X Y ⊆ {y | f y = c0})
    (hint : openSegment ℝ X Y ⊆ interior D.target.carrier)
    (hwall : ∀ y ∈ openSegment ℝ X Y, ∀ i, y ∉ interior (D.tile i).carrier)
    (hNS1 : ∀ e ∈ D.toDissection.lineChain f c0, ((D.tile e.1).edge e.2 ∩ segment ℝ X Y).Subsingleton ∨
      (D.tile e.1).edge e.2 ⊆ segment ℝ X Y)
    (hNS2 : ∀ e ∈ D.toDissection.lineChain (-f) (-c0), ((D.tile e.1).edge e.2 ∩ segment ℝ X Y).Subsingleton ∨
      (D.tile e.1).edge e.2 ⊆ segment ℝ X Y)
    (Hnear : ∀ e ∈ D.toDissection.lineChain f c0, (D.tile e.1).edge e.2 ⊆ segment ℝ X Y → elen D e = sideLen D 2)
    (Hfar : ∀ part : Finset (Fin N × Fin 3), part ⊆ D.toDissection.lineChain (-f) (-c0) →
      (∀ e ∈ part, (D.tile e.1).edge e.2 ⊆ segment ℝ X Y) → ∑ e ∈ part, elen D e = dist X Y →
      ∃ e ∈ part, elen D e ≠ sideLen D 2) : False := by
  classical
  obtain ⟨p1, hp1, hin1, -, hsum1, -⟩ := interior_segment_walk D.toDissection f c0 hf hXY hS hint hwall hNS1
  have hf' : -f ≠ 0 := neg_ne_zero.mpr hf
  have hS' : segment ℝ X Y ⊆ {y | (-f) y = -c0} := by
    intro z hz; have := hS hz; simp only [Set.mem_setOf_eq] at this ⊢; simp [this]
  obtain ⟨p2, hp2, hin2, -, hsum2, -⟩ := interior_segment_walk D.toDissection (-f) (-c0) hf' hXY hS' hint hwall hNS2
  have hc1 : ∀ e ∈ p1, elen D e = sideLen D 2 := fun e he => Hnear e (hp1 he) (hin1 e he)
  obtain ⟨e, he, hne⟩ := Hfar p2 hp2 hin2 hsum2
  obtain ⟨j, u, v, hj, hrel⟩ := relation_of_two_partitions D (S1 := p1) (S2 := p2) (L := dist X Y) hsum1 hsum2 hc1 ⟨e, he, hne⟩
  exact hno ⟨j, u, v, hj, hrel⟩

end Erdos634.Draft.BeesonL77

#print axioms Erdos634.Draft.BeesonL77.wall_relation_contra
