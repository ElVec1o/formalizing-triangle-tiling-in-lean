import Erdos634.Draft.BeesonL77F
import Erdos634.Draft.BeesonL72N

/-!
# Beeson 1206.1974 v7, Lemma 7.2 (i): reduction of `h_i` to `LinkOfMismatch` (`h_i_of_mismatch`)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.1, Lemma 7.2 (i): "let `R` lie on the internal segment containing that edge, as far as possible from `Q`"),
Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

`LinkOfMismatch D c` (a NAMED HYPOTHESIS, NOT proved) is the construction half of Lemma 7.2 (i): if at a vertex `Q` the interior fan has two sectors `y`, `z` sharing a ray `rho` (`Par (F.p z) (F.q y)`)
carrying, on the two sides of `rho`, one `c` edge and one non-`c` edge, then some `R` makes `QR` a `LinkC'` link.  It is exactly `wall_walk_maximal` (maximal run of `c` edges on the
`c` side, the relation argument `wall_relation_contra`, and the `LinkC'` clauses); its ingredients so far proved: `relation_of_two_partitions`, `wall_hyps_of_internal`, `straddle_dichotomy`,
`hNS_or_straddle`, `wall_relation_contra`, `edge_len_unique`.
`h_i_of_mismatch`: `LinkOfMismatch` + `lemma71_real` give `h_i` of `lemma72_ii`.  Also: the same `LinkOfMismatch` at a BOUNDARY vertex would give `BoundaryAnalogue` (see PROGRESS_L71.md).
-/

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.BeesonL71 Erdos634.BeesonMap22a Erdos634.BeesonL71

namespace Erdos634.Draft.BeesonL77

variable {N : ℕ}

/-- The construction half of Lemma 7.2 (i) (NOT proved; see the docstring). -/
def LinkOfMismatch (D : CongruentDissection N) (c : ℝ) : Prop :=
  ∀ (Q : Plane) (F : ExtFan D.toDissection Q Empty) (y z : AtV D.toDissection Q),
    Par (F.p z) (F.q y) →
    ((nsq (F.q y) = c ^ 2 ∧ nsq (F.p z) ≠ c ^ 2) ∨ (nsq (F.q y) ≠ c ^ 2 ∧ nsq (F.p z) = c ^ 2)) →
    ∃ R, LinkC' D.toDissection c Q R

theorem h_i_of_mismatch (D : CongruentDissection N) (kR : Fin 3) (hR : mA D kR = Real.pi / 2)
    (hαβ : mA D (kR + 1) ≠ mA D (kR + 2)) (hH : L71Hyp (mA D (kR + 1)) (mA D (kR + 2))) {c : ℝ}
    (hc : c = dist (D.model.pts (kR + 1)) (D.model.pts (kR + 2))) (hLM : LinkOfMismatch D c) :
    ∀ P Q : Plane, LinkC' D.toDissection c P Q → ∃ R, LinkC' D.toDissection c Q R := by
  intro P Q hL
  obtain ⟨F, y, z, hpar, hx⟩ := lemma71_real D kR hR hαβ hH hc (linkC'_linkC hL)
  exact hLM Q F y z hpar hx

end Erdos634.Draft.BeesonL77

#print axioms Erdos634.Draft.BeesonL77.h_i_of_mismatch
