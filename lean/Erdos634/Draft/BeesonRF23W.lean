import Erdos634.Draft.BeesonRF23E
import Erdos634.Draft.BeesonMap28c
import Erdos634.Draft.FDC63
import Erdos634.Draft.BeesonColoringWitness77
import Erdos634.Tiling44Bridge
import Erdos634.Tiling99Bridge
import Erdos634.R143TilingBridge

/-!
# Maximal segments: witnesses on the real tilings 28, 44, 63, 77, 99, 143

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4), Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

`maxSeg_exists_real`: on every `Dissection` there is a maximal segment (through any tile edge) whose endpoints are tile vertices.  `maxSeg_witness_*`: this is instantiated on the
real kernel-checked tilings (so the definition `MaxSeg` and the existence theorem are not vacuous).  The essential-segment hypothesis `vS S d ≠ vS S (-d)` is NOT witnessed on a
named tiling here (no explicit maximal segment of a tiling is computed; `msOf` is a choice).
-/

namespace Erdos634.Draft.BeesonRF23

open Erdos634.Geometry

theorem maxSeg_exists_real {N : ℕ} (D : Dissection N) :
    ∃ X Y : Plane, MaxSeg D X Y ∧ TileVert D X ∧ TileVert D Y ∧ Seg D X Y ∧
      D.eSet (⟨0, D.pos⟩, 0) ⊆ segment ℝ X Y := by
  obtain ⟨X, Y, h, hs⟩ := exists_maxSeg_edge D (⟨0, D.pos⟩, 0)
  exact ⟨X, Y, h, (maxSeg_endpoints_vert h).1, (maxSeg_endpoints_vert h).2, h.1, hs⟩

theorem maxSeg_witness_28 : ∃ D : CongruentDissection 28, ∃ X Y : Plane, MaxSeg D.toDissection X Y ∧
    TileVert D.toDissection X ∧ TileVert D.toDissection Y := by
  obtain ⟨D, -⟩ := Erdos634.Draft.BeesonMap28c.lemma24_witness
  obtain ⟨X, Y, h, h1, h2, -⟩ := maxSeg_exists_real D.toDissection
  exact ⟨D, X, Y, h, h1, h2⟩

theorem maxSeg_witness_44 : ∃ D : CongruentDissection 44, ∃ X Y : Plane, MaxSeg D.toDissection X Y ∧
    TileVert D.toDissection X ∧ TileVert D.toDissection Y := by
  obtain ⟨E, -⟩ := Erdos634.Tiling44Bridge.exists_dissection_44_mul_sq 1 (by norm_num)
  have E' : CongruentDissection 44 := by simpa using E
  obtain ⟨X, Y, h, h1, h2, -⟩ := maxSeg_exists_real E'.toDissection
  exact ⟨E', X, Y, h, h1, h2⟩

theorem maxSeg_witness_63 : ∃ D : CongruentDissection 63, ∃ X Y : Plane, MaxSeg D.toDissection X Y ∧
    TileVert D.toDissection X ∧ TileVert D.toDissection Y := by
  obtain ⟨D, -⟩ := Erdos634.Draft.FDC63.thm63_paper
  obtain ⟨X, Y, h, h1, h2, -⟩ := maxSeg_exists_real D.toDissection
  exact ⟨D, X, Y, h, h1, h2⟩

theorem maxSeg_witness_77 : ∃ D : CongruentDissection 77, ∃ X Y : Plane, MaxSeg D.toDissection X Y ∧
    TileVert D.toDissection X ∧ TileVert D.toDissection Y := by
  obtain ⟨D, -⟩ := Erdos634.BeesonColoring.W77.exists_D77
  obtain ⟨X, Y, h, h1, h2, -⟩ := maxSeg_exists_real D.toDissection
  exact ⟨D, X, Y, h, h1, h2⟩

theorem maxSeg_witness_99 : ∃ D : CongruentDissection 99, ∃ X Y : Plane, MaxSeg D.toDissection X Y ∧
    TileVert D.toDissection X ∧ TileVert D.toDissection Y := by
  obtain ⟨E, -⟩ := Erdos634.Tiling99Bridge.exists_dissection_99_mul_sq 1 (by norm_num)
  have E' : CongruentDissection 99 := by simpa using E
  obtain ⟨X, Y, h, h1, h2, -⟩ := maxSeg_exists_real E'.toDissection
  exact ⟨E', X, Y, h, h1, h2⟩

theorem maxSeg_witness_143 : ∃ D : CongruentDissection 143, ∃ X Y : Plane, MaxSeg D.toDissection X Y ∧
    TileVert D.toDissection X ∧ TileVert D.toDissection Y := by
  obtain ⟨D, -⟩ := Erdos634.R143TilingBridge.r143_dissection_shape
  obtain ⟨X, Y, h, h1, h2, -⟩ := maxSeg_exists_real D.toDissection
  exact ⟨D, X, Y, h, h1, h2⟩

end Erdos634.Draft.BeesonRF23

#print axioms Erdos634.Draft.BeesonRF23.maxSeg_exists_real
#print axioms Erdos634.Draft.BeesonRF23.maxSeg_witness_28
#print axioms Erdos634.Draft.BeesonRF23.maxSeg_witness_44
#print axioms Erdos634.Draft.BeesonRF23.maxSeg_witness_63
#print axioms Erdos634.Draft.BeesonRF23.maxSeg_witness_77
#print axioms Erdos634.Draft.BeesonRF23.maxSeg_witness_99
#print axioms Erdos634.Draft.BeesonRF23.maxSeg_witness_143
