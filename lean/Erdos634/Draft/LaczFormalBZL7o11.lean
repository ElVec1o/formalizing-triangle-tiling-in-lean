-- Draft/LaczFormalBZL7o11.lean -- Case O, extraction from a `PolyTiling`: every polygon corner angle is d alpha + e pi/3 with integers d, e (no gamma corner).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 48 (2012) Thm 2.1), Beeson-Zhang (arXiv 2604.01314, Lemma 3.4-3.6).
import Erdos634.Draft.LaczFormalBZL7j1
import Erdos634.Draft.LaczFormalBZL7o10

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement
open Erdos634.Draft.LaczFormal.RG

namespace Erdos634.Draft.LaczFormal.CaseO

variable {N M : ℕ} [NeZero M]

theorem poly_angles_int (T : PolyTiling N M) {α a b c : ℝ}
    (h : T.C.model.TwoPiThreeData α a b c) (hn : NoGammaCorner T.C T.P) :
    ∀ i : Fin M, ∃ d e : ℤ, T.P.angle i = d * α + e * (Real.pi / 3) := by
  refine poly_setup T h ?_
  intro Dr _ hreg idx hidx hidxA e0 e1 e2 hA0 hA1 hA2 htile i
  have hv : ∃ j k', (Dr.tile j).pts k' = T.P.v i := poly_vertex_is_tile_vertex Dr.toRegionDissection T.P hreg i
  have hc2 := hcorn_of_noGamma Dr T.P idx hidxA hA2 (fun k i v hv => by rw [htile i] at hv ⊢; exact hn k i v hv) (i - 1)
  have hcA := corner_A Dr T.P hreg idx hidxA (i - 1) (by rw [sub_add_cancel]; exact hv)
  have e : i - 1 + 1 = i := sub_add_cancel i 1
  rw [e] at hc2 hcA
  unfold Asum at hcA
  rw [Fin.sum_univ_three, hc2, hA0, hA1] at hcA
  refine ⟨(Erdos634.Draft.LaczFormal.RG.cnt Dr idx (T.P.v i) 0 : ℤ) - (Erdos634.Draft.LaczFormal.RG.cnt Dr idx (T.P.v i) 1 : ℤ), (Erdos634.Draft.LaczFormal.RG.cnt Dr idx (T.P.v i) 1 : ℤ), ?_⟩
  rw [← hcA]
  push_cast
  ring

#print axioms Erdos634.Draft.LaczFormal.CaseO.poly_angles_int

end Erdos634.Draft.LaczFormal.CaseO
