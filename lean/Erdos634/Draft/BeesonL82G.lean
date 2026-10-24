import Erdos634.Draft.BeesonL82F
import Erdos634.Draft.BeesonL77B

/-!
# Beeson 1206.1974 v7, Lemma 7.5 (i) / BM-L75, M1+M2+M3 assembled on a given wall: `link_of_wall`

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.2 (i)), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

`link_of_wall`: given an internal segment `[Q, Y]` (the wall through the mismatch ray; its existence is NOT proved here), a near (c) chain edge and a far (non-c) chain edge starting at `Q` along
the ray, no chain edge of either side straddling `Y`, `NoRelation D`, and left-maximality of `Q` along the ray, there is `R = Q + rho (Y - Q)` such that EITHER `Q R` is a `LinkC'` link of
`Gamma_c` OR the far ray edge `e0` is longer than the whole maximal `c`-run (`R` in the open interior of `e0`).  The second alternative is a PRECISE OBSTRUCTION: it violates clause (ii) of
`LinkC'` as formalized (`Supp` demands the supported far tile to lie inside `[Q, R]`), while the printed Def. 6.1 (ii) only asks that the first far tile does not have its c edge on `QR`.
-/

open Erdos634.Geometry Erdos634.Draft.BeesonL71 Erdos634.Draft.BeesonL81 Erdos634.BeesonFan5 Erdos634.Draft.BeesonL77
  Erdos634.EdgeWordConversion Erdos634.Draft.BeesonFan9

namespace Erdos634.Draft.BeesonL82

variable {N : ℕ}

theorem ray_mem_open {X v : Plane} {ρ s : ℝ} (hρ : 0 < ρ) (hs : ρ < s) : X + ρ • v ∈ openSegment ℝ X (X + s • v) := by
  have hs0 : 0 < s := hρ.trans hs
  refine ⟨1 - ρ / s, ρ / s, ?_, by positivity, by ring, ?_⟩
  · rw [sub_pos]; exact (div_lt_one hs0).mpr hs
  · rw [smul_add, smul_smul]
    have e1 : ρ / s * s = ρ := by field_simp
    rw [e1]; module

theorem ray_mem_open' {X v : Plane} {ρ s : ℝ} (hρ : 0 < ρ) (hs : ρ < s) : X + ρ • v ∈ openSegment ℝ (X + s • v) X := by
  rw [openSegment_symm]; exact ray_mem_open hρ hs

theorem cross_zero_of_val {Q Y p : Plane} {g : Plane →ₗ[ℝ] ℝ} {g0 eps : ℝ} (hgf : ∀ y, g y = g0 + eps * cross (Y - Q) (y - Q))
    (heps : eps = 1 ∨ eps = -1) (h : g p = g0) : cross (Y - Q) (p - Q) = 0 := by
  have := hgf p
  rcases heps with rfl | rfl <;> linarith

end Erdos634.Draft.BeesonL82
