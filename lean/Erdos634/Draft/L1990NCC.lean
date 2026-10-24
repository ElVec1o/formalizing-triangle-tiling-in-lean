import Mathlib
import Erdos634.Draft.L1990NCB

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 1 -- non-convex part NC-C: the precise residual statement

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Lemma 3, Theorem 1), Beeson-Zhang.

`AffineGaps R x1` is the vertical-section statement that the printed Lemma 3 gets from "every vertex at abscissa `x1` is a convex
vertex and every open vertical segment through it meets the interior": the section length of the region is an AFFINE function of the
abscissa on every gap `(a, b)` of tile-vertex abscissas around `x1`.  An affine function is concave, so `AffineGaps` implies `GeomNC`
(proved here).  For a polygon `P` and `x1` NOT an abscissa of a vertex of `P` (e.g. `x1 not in F` with all vertices of `P` having
coordinates in `F`), the remaining content is: the open strip `a < x < b` contains no vertex of `P`, hence the frontier of `P` in the
strip is a finite family of non-crossing non-vertical segments spanning the strip, and the section length is a constant signed sum
of their affine ordinates.  That lemma (`PolygonStripAffine`) is the exact missing statement, recorded in NOTES.md.
-/

namespace Erdos634.Laczkovich.L1990NC

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Laczkovich.L1990F3 Erdos634.Laczkovich.L1990F4a
open Erdos634.Laczkovich.L1990F4b Erdos634.Laczkovich.L1990F5

theorem concaveOnIoo_of_affine {g : ℝ → ℝ} {a b α β : ℝ} (h : ∀ x, a < x → x < b → g x = α + β * x) :
    ConcaveOnIoo g a b := by
  intro u w p q hu1 hu2 hw1 hw2 hp hq hpq
  have hm1 : a < (p * u + q * w) / (p + q) := by
    rw [lt_div_iff₀ hpq]
    rcases hp.eq_or_lt with h0 | h0
    · subst h0; nlinarith
    · nlinarith [mul_nonneg hq (sub_nonneg.2 hw1.le)]
  have hm2 : (p * u + q * w) / (p + q) < b := by
    rw [div_lt_iff₀ hpq]
    rcases hp.eq_or_lt with h0 | h0
    · subst h0; nlinarith
    · nlinarith [mul_nonneg hq (sub_nonneg.2 hw2.le)]
  rw [h u hu1 hu2, h w hw1 hw2, h _ hm1 hm2]
  apply le_of_eq
  field_simp
  ring

/-- Affine section length on every gap around `x1`. -/
def AffineGaps {N : ℕ} (R : RegionDissection N) (x1 : ℝ) : Prop :=
  ∀ a b : ℝ, a ∈ absc R → b ∈ absc R → a < x1 → x1 < b →
    (∀ y ∈ absc R, y ≤ a ∨ y = x1 ∨ b ≤ y) → ∃ α β : ℝ, ∀ x, a < x → x < b → Lsec R.region x = α + β * x

theorem geomNC_of_affineGaps {N : ℕ} (R : RegionDissection N) {x1 : ℝ} (h : AffineGaps R x1) : GeomNC R x1 := by
  intro a b ha hb h1 h2 h3
  obtain ⟨α, β, hab⟩ := h a b ha hb h1 h2 h3
  exact concaveOnIoo_of_affine hab

/-- **Abscissa half of Theorem 1 for an arbitrary region dissection** from the strip-affine statement at the abscissas outside `F`. -/
theorem abscissas_in_field_of_affineGaps {N : ℕ} (R : RegionDissection N) (F : Subfield ℝ)
    (hF : ∀ i, SlopeIn F (R.tile i)) (hne : (absc R).Nonempty)
    (h0 : (absc R).min' hne ∈ F) (hp : (absc R).max' hne ∈ F)
    (hgeom : ∀ x ∈ absc R, x ∉ F → AffineGaps R x) : ∀ x ∈ absc R, x ∈ F :=
  abscissas_in_field_nc R F hF hne h0 hp (fun x hx hxF => geomNC_of_affineGaps R (hgeom x hx hxF))

end Erdos634.Laczkovich.L1990NC

#print axioms Erdos634.Laczkovich.L1990NC.abscissas_in_field_of_affineGaps
