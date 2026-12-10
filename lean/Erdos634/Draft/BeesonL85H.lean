import Erdos634.Draft.BeesonL85G
import Erdos634.Draft.BeesonL84E

/-!
# Beeson 1206.1974 v7, Lemma 7.2 (ii) / Cor. 7.3, BM-L75, STEP R4d(e): no link of the printed graph starts at a boundary point

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.2 (ii), Corollary 7.3), Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

`no_boundary_start`: for a congruent dissection by the right tile (hypotheses of `link_next_print`, including `NoRelation D`) and a point `q` NOT in the interior of the target, there is no link `q -> r` of `LinkCPrint D c`.
Proof: `link_next_print` (every link is followed by a link), `tail_unique` (in-degree at most 1), `lemma71_real_w` (heads are interior points), finiteness of the vertex set, and the pigeonhole `no_boundary_chain`.
This is the printed step "links of Gamma_c cannot terminate on the boundary" / the degree count of Lemma 7.2 (ii) in the form actually needed by Corollary 7.3; the START of a link at a boundary
point (the boundary analogue of `link_of_mismatch_print`, where `q` is not an interior vertex) is NOT in this file: it is `BeesonL86D.boundary_analogue` (via `link_of_mismatch_print_g`, `boundary_hseg`, `leftMax_boundary`); the top theorem is `BeesonL86E.lemma75iInputs'''_proved`.
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.EdgeWordConversion Erdos634.BeesonL71 Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.BeesonL71 Erdos634.Draft.BeesonL77
  Erdos634.Draft.BeesonL82 Erdos634.Draft.BeesonL83 Erdos634.Draft.BeesonL84

namespace Erdos634.Draft.BeesonL85

variable {N : ℕ}

theorem no_boundary_start (D : CongruentDissection N) (kR : Fin 3) (hR : mA D kR = Real.pi / 2)
    (hH : L71Hyp (mA D (kR + 1)) (mA D (kR + 2))) {c : ℝ}
    (hc : c = dist (D.model.pts (kR + 1)) (D.model.pts (kR + 2))) (hcs : c = sideLen D 2) (hno : NoRelation D)
    {q : Plane} (hq : q ∉ interior D.target.carrier) (hstart : ∃ r, LinkCPrint D.toDissection c q r) : False := by
  have hF : {Y : Plane | IsVert D.toDissection Y}.Finite :=
    (Set.finite_range (fun p : Fin N × Fin 3 => (D.tile p.1).pts p.2)).subset
      (fun Y ⟨i, k, h⟩ => ⟨(i, k), h⟩)
  refine no_boundary_chain (fun x y => LinkCPrint D.toDissection c x y) {Y : Plane | IsVert D.toDissection Y} hF
    (fun y => y ∉ interior D.target.carrier) ?_ ?_ ?_ hq hstart
  · intro x y h
    exact link_next_print D kR hR hH hc hcs hno h
  · intro x x' y h h'
    exact tail_unique D.toDissection c h h'
  · intro x y h
    exact ⟨h.1.2.2.1, not_not.mpr (lemma71_real_w D kR hR hH hc (linkUse_of_linkCPrint h)).1⟩

end Erdos634.Draft.BeesonL85

#print axioms Erdos634.Draft.BeesonL85.no_boundary_start
