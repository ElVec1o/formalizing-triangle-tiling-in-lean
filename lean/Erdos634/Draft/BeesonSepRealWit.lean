import Erdos634.Draft.BeesonSepReal
import Erdos634.TP_erdos

/-!
# Witness for `BeesonSepReal`: the median cut `TPErdos.wallDissection : Dissection 2`
NOTE, UNAUDITED.  Credit: Beeson (1206.2229 v4 Lemma 29), Beeson-Rosu, Laczkovich, Beeson-Zhang, Paliy.
Tiles `A = (0,0),(1,1),(2,0)` and `B = (0,0),(0,2),(1,1)` share the edge from `(0,0)` to `(1,1)`
(`A.pts 0 = B.pts 0`, `A.pts 1 = B.pts 2`); the hypotheses of `Dissection_shared_edge_opposite` hold and the
conclusion is the genuine strict inequality (not an empty statement).
-/
namespace Erdos634.BeesonSep
open Erdos634.Geometry Erdos634.TPErdos Erdos634.CertCoord

theorem wall_shared_edge_witness :
    cross ((wallDissection.tile 0).pts 1 - (wallDissection.tile 0).pts 0)
        ((wallDissection.tile 0).pts 2 - (wallDissection.tile 0).pts 0) *
      cross ((wallDissection.tile 0).pts 1 - (wallDissection.tile 0).pts 0)
        ((wallDissection.tile 1).pts 1 - (wallDissection.tile 0).pts 0) < 0 := by
  refine Dissection_shared_edge_opposite wallDissection (i := 0) (j := 1) (by decide)
    (a := 0) (b := 1) (r := 2) (a' := 0) (b' := 2) (r' := 1) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ?_ ?_
  · simp [wallTiles, wallTileA, wallTileB, mkTri, mkPt]
  · simp [wallTiles, wallTileA, wallTileB, mkTri, mkPt]

#print axioms Erdos634.BeesonSep.sep_of_dissection
#print axioms Erdos634.BeesonSep.wall_shared_edge_witness

end Erdos634.BeesonSep
