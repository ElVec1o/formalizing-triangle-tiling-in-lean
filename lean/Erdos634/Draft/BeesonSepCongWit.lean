import Erdos634.Draft.BeesonSepCong
import Erdos634.CevianTiling28Bridge

/-!
# Witness for `BeesonSepCong`: the 28-tiling is a real `CongruentDissection` with a scalene model
NOTE, UNAUDITED.  Credit: Beeson (1206.2229 v4 Lemmas 29, 30), Beeson-Rosu, Zhang, Laczkovich, Paliy.
`CevianTiling28Bridge.dissection` has model the tile `(0,0),(32,0),(21,3 sqrt 15)` with squared sides `1024, 468, 148`
(computed by `decide`), pairwise distinct; so the hypothesis `ScaleneTri` of `lemma29_real` holds on a genuine dissection
(28 tiles), and `Cong`, `Sep` are the derived ones.
-/
namespace Erdos634.BeesonSepCong
open Erdos634.Geometry Erdos634.CevianTiling28Bridge

theorem key_ne : ∀ p q p' q' : Fin 3, p ≠ q → p' ≠ q' → ¬ ((p = p' ∧ q = q') ∨ (p = q' ∧ q = p')) →
    (CevianTiling28.dist2 (vertexOf CevianTiling28.tiles.headI p) (vertexOf CevianTiling28.tiles.headI q)).2 = 0 ∧
    (CevianTiling28.dist2 (vertexOf CevianTiling28.tiles.headI p') (vertexOf CevianTiling28.tiles.headI q')).2 = 0 ∧
    (CevianTiling28.dist2 (vertexOf CevianTiling28.tiles.headI p) (vertexOf CevianTiling28.tiles.headI q)).1 ≠
    (CevianTiling28.dist2 (vertexOf CevianTiling28.tiles.headI p') (vertexOf CevianTiling28.tiles.headI q')).1 := by
  decide

theorem model_scalene : ScaleneTri (CevianTiling28Bridge.dissection.model) := by
  intro p q p' q' hpq hpq' h
  by_contra hn
  have h1 := pieceTri_dist_sq _ headI_mem_tiles p q
  have h2 := pieceTri_dist_sq _ headI_mem_tiles p' q'
  obtain ⟨a, b, c⟩ := key_ne p q p' q' hpq hpq' hn
  change dist ((pieceTri headI_mem_tiles).pts p) ((pieceTri headI_mem_tiles).pts q) ^ 2 =
    dist ((pieceTri headI_mem_tiles).pts p') ((pieceTri headI_mem_tiles).pts q') ^ 2 at h
  rw [h1, h2] at h
  simp only [Erdos634.Z15Real.toR, a, b] at h
  apply c
  exact_mod_cast (by simpa using h)

/-- instance of `lemma29_real` shape: the hypotheses `Cong`, `Sep` and `Model.distinct` all hold on the 28-tiling. -/
theorem wit_cong_sep :
    BeesonCol6.Cong (modelOf _ model_scalene) (vrel CevianTiling28Bridge.dissection) ∧
    BeesonCol6.Sep (vrel CevianTiling28Bridge.dissection) :=
  ⟨cong_of_congruent _ model_scalene, sep_of_congruent _⟩

#print axioms Erdos634.BeesonSepCong.model_scalene
#print axioms Erdos634.BeesonSepCong.wit_cong_sep
end Erdos634.BeesonSepCong
