import Mathlib
import Erdos634.CertCoord
import Erdos634.Draft.LaczComb2VWB
import Erdos634.Draft.LaczComb2VWC

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 20(i) -- the use of Theorem 2 (G2, consumer step only)

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorem 20 and its proof, l.596-623 of the source
text), Beeson-Zhang.  Formalization debt, not progress on the /goal outcomes.

Printed proof of Theorem 20(i): "We may assume that P has two vertices with rational coordinates ... By Theorem 2, we
have F_P subset Q(cot a, cot b, cot c).  Since cot a, cot b, cot c belong to F_A, this implies F_P subset F_A."

What is formalized here is exactly that step, for an arbitrary dissection into triangles, and an arbitrary subfield `G`
containing the cotangents of all tile angles (for a tiling by copies of a triangle `A` with angles `a, b, c`, take
`G = Q(cot a, cot b, cot c)`; the similar-tile hypothesis, Definitions 17-18 and the identification `F_A = Q(cos a sin b /
sin c, sin a sin b / sin c)` of Lemma 19 are NOT formalized here, so Theorem 20 itself is not claimed):
`field_le_of_cot_in` (`F_A <= G`), `thm20_step` (in a frame with two vertices at `(0,0), (1,0)`, all vertex and tile-vertex
coordinates of the image lie in `G`), and `thm20_step_rational_frame` (if `K` already has two vertices with rational
coordinates, all vertex and tile coordinates of `K` itself lie in `G`).
-/

namespace Erdos634.Laczkovich.LaczComb2V

open Erdos634.Geometry Erdos634.CertCoord Erdos634.RegionDissection Erdos634.DissectionMap
open Erdos634.Laczkovich.L1990T1D (allAngles)

theorem field_le_of_cot_in {N : ℕ} (R : RegionDissection N) (G : Subfield ℝ)
    (hG : ∀ a ∈ allAngles R, Real.cot a ∈ G) : cotFieldA R ≤ G := by
  rw [(cotFieldA_eq_closure_cot R).2]
  exact (Subfield.closure_le).2 (by rintro _ ⟨a, ha, rfl⟩; exact hG a ha)

theorem thm20_step {N M : ℕ} (R : RegionDissection N) (v : Fin M → Plane)
    (hR : R.region = convexHull ℝ (Set.range v))
    (hex : ∃ p ∈ (R.region).extremePoints ℝ, ∃ q ∈ (R.region).extremePoints ℝ, p ≠ q)
    (G : Subfield ℝ) (hG : ∀ a ∈ allAngles R, Real.cot a ∈ G) :
    ∃ (p q : Plane) (a b : ℝ) (hab : a ^ 2 + b ^ 2 ≠ 0),
      simE p a b hab p = mkPt 0 0 ∧ simE p a b hab q = mkPt 1 0 ∧
      (∀ w ∈ ((mapRegionDissection (simE p a b hab) R).region).extremePoints ℝ, w 0 ∈ G ∧ w 1 ∈ G) ∧
      (∀ (i : Fin N) (k : Fin 3), (simE p a b hab ((R.tile i).pts k)) 0 ∈ G ∧
        (simE p a b hab ((R.tile i).pts k)) 1 ∈ G) := by
  obtain ⟨p, q, a, b, hab, -, -, h1, h2, -, -, h3, h4⟩ := laczkovich1990_thm2_frame R v hR hex
  have hle := field_le_of_cot_in R G hG
  exact ⟨p, q, a, b, hab, h1, h2, fun w hw => ⟨hle (h3 w hw).1, hle (h3 w hw).2⟩,
    fun i k => ⟨hle (h4 i k).1, hle (h4 i k).2⟩⟩

/-- If `K` already has two vertices with coordinates in `Q` (hence in `G`), all vertex and tile coordinates of `K` lie in `G`. -/
theorem thm20_step_rational_frame {N M : ℕ} (R : RegionDissection N) (v : Fin M → Plane)
    (hR : R.region = convexHull ℝ (Set.range v))
    (hK : ∃ p ∈ (R.region).extremePoints ℝ, ∃ q ∈ (R.region).extremePoints ℝ, p ≠ q ∧
      (∃ r : ℚ, (r : ℝ) = p 0) ∧ (∃ r : ℚ, (r : ℝ) = p 1) ∧ (∃ r : ℚ, (r : ℝ) = q 0) ∧ (∃ r : ℚ, (r : ℝ) = q 1))
    (G : Subfield ℝ) (hG : ∀ a ∈ allAngles R, Real.cot a ∈ G) :
    (∀ w ∈ (R.region).extremePoints ℝ, w 0 ∈ G ∧ w 1 ∈ G) ∧
    (∀ (i : Fin N) (k : Fin 3), (R.tile i).pts k 0 ∈ G ∧ (R.tile i).pts k 1 ∈ G) := by
  obtain ⟨p, hp, q, hq, hpq, ⟨r1, h1⟩, ⟨r2, h2⟩, ⟨r3, h3⟩, ⟨r4, h4⟩⟩ := hK
  have hle := field_le_of_cot_in R G hG
  have hQ : ∀ r : ℚ, (r : ℝ) ∈ cotFieldA R := fun r => SubfieldClass.ratCast_mem _ r
  have := laczkovich1990_thm2_verbatim R v hR
    ⟨p, hp, q, hq, hpq, h1 ▸ hQ r1, h2 ▸ hQ r2, h3 ▸ hQ r3, h4 ▸ hQ r4⟩
  exact ⟨fun w hw => ⟨hle (this.1 w hw).1, hle (this.1 w hw).2⟩,
    fun i k => ⟨hle (this.2 i k).1, hle (this.2 i k).2⟩⟩

end Erdos634.Laczkovich.LaczComb2V

#print axioms Erdos634.Laczkovich.LaczComb2V.thm20_step
#print axioms Erdos634.Laczkovich.LaczComb2V.thm20_step_rational_frame
