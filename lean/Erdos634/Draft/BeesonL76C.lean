import Erdos634.Draft.BeesonL76B

/-!
# Beeson 1206.1974 v7, Cor 7.3 boundary analogue, chunk C: `boundary_mismatch` (fan-level parity at a boundary vertex)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.1 and Cor 7.3), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

WHAT IS PROVED.  `boundary_mismatch`: let `V` be a vertex in the interior of a side of the target (`F : ExtFan _ V Unit`, one virtual sector = the exterior half-plane),
right-tile model (`kR`, `c` the hypotenuse, `alpha <> beta`, `L71Hyp alpha beta`), every tile at `V` having `V` as a vertex.  Let `s`, `t` be the first and last tile of
the side half-fan (their end spokes run along the side in the two directions).  If EXACTLY ONE of the two end spokes carries a `c` edge, then two consecutive tiles of the
half-fan have, on their common (interior) ray, a `c` edge on exactly one side: the boundary form of the printed "a/c or b/c edge at Q" of Lemma 7.1.

WHAT IS NOT PROVED (the exact reduction of `BoundaryAnalogue`).  `BoundaryAnalogue` follows from `boundary_mismatch` only together with
 (E) the edge identification: the end spokes `F.p s`, `F.q t` are the two side edges at `V` (`OnSide D k e`) with `nsq = elen^2`;
 (G) that a mismatch ray at a boundary point is impossible: it starts an outgoing link of Gamma_c at a boundary point, which has no incoming link, contradicting
     Lemma 7.2 (i)/(ii) (`h_i`, unproved: wall walk to the maximal `R` and exclusion of `j c = u a + v b`) and the finite in-degree = out-degree count.
Parity alone cannot give `BoundaryAnalogue`: the labels of the two edges on a shared ray may differ (that is exactly the mismatch).
-/

open scoped Classical

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.CertCoord Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.BeesonFan Erdos634.BeesonL71

namespace Erdos634.Draft.BeesonL71

variable {N : ℕ}

theorem boundary_mismatch (D : CongruentDissection N) {V : Plane} (F : ExtFan D.toDissection V Unit) (m : Fin 3)
    (h0 : D.target.basis.coord m V = 0) (hpos : ∀ j, j ≠ m → 0 < D.target.basis.coord j V)
    (hn : 0 < Fintype.card (AtV D.toDissection V)) (kR : Fin 3)
    (hR : mA D kR = Real.pi / 2) (hαβ : mA D (kR + 1) ≠ mA D (kR + 2))
    (hH : L71Hyp (mA D (kR + 1)) (mA D (kR + 2))) {c : ℝ}
    (hc : c = dist (D.model.pts (kR + 1)) (D.model.pts (kR + 2)))
    (hvs : ∀ x : AtV D.toDissection V, ∃ k, (D.tile x.1).pts k = V) :
    ∃ s t : AtV D.toDissection V, Par (F.p s) (F.qe ()) ∧ Par (F.pe ()) (F.q t) ∧
      (((nsq (F.p s) ≠ c ^ 2 ∧ nsq (F.q t) = c ^ 2) ∨ (nsq (F.p s) = c ^ 2 ∧ nsq (F.q t) ≠ c ^ 2)) →
        ∃ a r j : ℕ, j < r ∧ ∃ y z : AtV D.toDissection V, F.e (a + j) = Sum.inl y ∧ F.e (a + j + 1) = Sum.inl z ∧
          ((nsq (F.q y) = c ^ 2 ∧ nsq (F.p z) ≠ c ^ 2) ∨ (nsq (F.q y) ≠ c ^ 2 ∧ nsq (F.p z) = c ^ 2))) := by
  obtain ⟨s, t, a, r, h1, h2, hea, her, hsum, hreal⟩ := side_half_fan D.toDissection F m h0 hpos hn
  exact ⟨s, t, h1, h2, fun hend => lemma71_fan_data D F kR hR hαβ hH hc s t a r hea her hsum hreal (hvs s) hend⟩

end Erdos634.Draft.BeesonL71

#print axioms Erdos634.Draft.BeesonL71.boundary_mismatch
