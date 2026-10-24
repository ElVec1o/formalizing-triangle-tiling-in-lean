import Erdos634.Draft.BeesonRF20F
import Erdos634.Draft.BeesonL72I

/-!
# Beeson 1206.2229 v4, Lemma 16: no ray at the tail `Q` of a reverse arrow carries an `a`-length edge on exactly one side (chunk G)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Lemmas 15 and 16; "in-degree of Q is zero ... so the out-degree is zero too, by Lemma 15"), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

`tail_no_mismatch`: let `Q` be an interior vertex with a fan `F` containing two distinct sectors of angle `gamma` (as at the tail of a reverse arrow), with the hypotheses of printed Lemma 15
(`3 alpha + 2 beta = pi`, `alpha/pi` irrational, no `a`-relation, `a = sideLen D 2`) and with "no line of the tiling passes through `Q`" (`hNL`, the printed phrase in the proof of Lemma 16:
no internal segment has `Q` in its open part; it gives left-maximality of every ray at `Q`).  Then no two consecutive sectors `y, z` of the fan (with vertices at `Q`) have exactly one `a`-length edge
on their common ray.  Proof: such a ray would give a link `Q R` (`link_of_mismatch_print`), Lemma 15 (`lemma15_degrees`, from `link_next_a_print`) then gives a link `X Q`, whose `PivStrong` puts `Q`
in the open interior of an edge of a tile, impossible since every tile at `Q` has `Q` as a vertex (`fan_classes`).
`hNL` is an EXTRA hypothesis relative to the printed statement (the print asserts it without proof); it is discharged for the arrow's own line only by the termination of the arrow.
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.Draft.BeesonL71 Erdos634.Draft.BeesonL83 Erdos634.Draft.BeesonL77 Erdos634.EdgeWordConversion
  Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.BeesonFan Erdos634.Draft.BeesonRF19

namespace Erdos634.Draft.BeesonRF20

variable {N : ℕ}

theorem hrel_of_perm (D : CongruentDissection N) (kA kB kG : Fin 3)
    (hperm : (kB = kA + 1 ∧ kG = kA + 2) ∨ (kB = kA + 2 ∧ kG = kA + 1))
    (hrel : 3 * mA D kA + 2 * mA D kB = Real.pi) :
    3 * mA D kA + 2 * mA D (kA + 1) = Real.pi ∨ 3 * mA D kA + 2 * mA D (kA + 2) = Real.pi := by
  rcases hperm with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; rw [← h1]; exact hrel
  · right; rw [← h1]; exact hrel

theorem tail_no_mismatch (D : CongruentDissection N) (kA kB kG : Fin 3)
    (hperm : (kB = kA + 1 ∧ kG = kA + 2) ∨ (kB = kA + 2 ∧ kG = kA + 1))
    (hrel : 3 * mA D kA + 2 * mA D kB = Real.pi) (hirr : ¬ ∃ q : ℚ, mA D kA = (q : ℝ) * Real.pi)
    (ha : sideLen D 2 = dist (D.model.pts (kA + 1)) (D.model.pts (kA + 2))) (hno : NoRelation D)
    {Q : Plane} (hQ : Q ∈ interior D.target.carrier) (F : ExtFan D.toDissection Q Empty)
    {x y : AtV D.toDissection Q} (hxy : x ≠ y) (hx : (D.tile x.1).localAngle Q = mA D kG)
    (hy : (D.tile y.1).localAngle Q = mA D kG)
    (hNL : ∀ U R : Plane, InternalSeg D.toDissection U R → Q ∉ openSegment ℝ U R)
    (y' z' : AtV D.toDissection Q) (hvy : ∃ k, (D.tile y'.1).pts k = Q) (hvz : ∃ k, (D.tile z'.1).pts k = Q)
    (hpar : Par (F.p z') (F.q y'))
    (hmm : (nsq (F.q y') = sideLen D 2 ^ 2 ∧ nsq (F.p z') ≠ sideLen D 2 ^ 2) ∨
      (nsq (F.q y') ≠ sideLen D 2 ^ 2 ∧ nsq (F.p z') = sideLen D 2 ^ 2)) : False := by
  have hrel' := hrel_of_perm D kA kB kG hperm hrel
  have hLM : ∀ d : Plane, toV2 d = F.q y' → ∀ t : ℝ, 0 < t → LeftMax D.toDissection Q (Q + t • d) :=
    fun d _ t _ ⟨U, hU, hQo⟩ => hNL U _ hU hQo
  obtain ⟨R, hR⟩ := link_of_mismatch_print D hno hQ F y' z' hvy hvz hpar hmm hLM
  have hnext : ∀ X Y, LinkCPrint D.toDissection (sideLen D 2) X Y → ∃ R, LinkCPrint D.toDissection (sideLen D 2) Y R :=
    fun _ _ h => link_next_a_print D kA hrel' hirr ha rfl hno h
  obtain ⟨⟨X, hX, -⟩, -⟩ := lemma15_degrees D.toDissection (sideLen D 2) hnext Q (Or.inr ⟨R, hR⟩)
  obtain ⟨-, -, σ, -, -, -, -, -, -, -, i, m, -, -, -, hQo⟩ := hX
  have hmem : Q ∈ (D.tile i).carrier :=
    (D.tile i).convex.segment_subset (subset_convexHull ℝ _ ⟨_, rfl⟩) (subset_convexHull ℝ _ ⟨_, rfl⟩)
      (openSegment_subset_segment ℝ _ _ hQo)
  obtain ⟨⟨k, hk⟩, -⟩ := fan_classes D kA kB kG hperm hrel F hxy hx hy ⟨i, hmem⟩
  obtain ⟨α, β, hα, hβ, hs, hq⟩ := hQo
  exact Erdos634.Draft.BeesonL72.vertex_not_in_open_edge (D.tile i) (k := k) (a := m + 1) (b := m + 2)
    ((by decide : ∀ m : Fin 3, m + 1 ≠ m + 2) m) hα hβ hs (by rw [hk, hq])

end Erdos634.Draft.BeesonRF20

#print axioms Erdos634.Draft.BeesonRF20.tail_no_mismatch
