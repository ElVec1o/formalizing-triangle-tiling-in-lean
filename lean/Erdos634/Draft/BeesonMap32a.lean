import Erdos634.Draft.BeesonFan4L21Wit
import Erdos634.MirrorGauge

/-!
# Beeson map, batch 32a (an earlier work stream): a reflected-orientation witness for `tile_vals` / `theorem3_free`

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Lemma 21, Theorem 3), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

`BeesonFan4L21.tile_vals` treats both orientations of a tile (det > 0 and det < 0 against the model).  The witness
`theorem3_free_witness` did not show that a REFLECTED tile occurs.  Here: for the real 28-tiling `D`, either `D` or
`D.mirror` (same model, every tile reflected; `MirrorGauge`) has tile 0 REFLECTED against its model, and `theorem3_free`
(whose proof applies `tile_vals` to every tile, including that one) applies to it with the same hypotheses, since the
model is the same.
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.Draft.BeesonMap29a

namespace Erdos634.Draft.BeesonMap32a

theorem mirror_tile_reflected {N : ℕ} (D : CongruentDissection N) (i : Fin N) (h : ¬ (D.tile i).Reflected D.model) :
    ((Erdos634.MirrorGauge.CongruentDissection.mirror D).tile i).Reflected (Erdos634.MirrorGauge.CongruentDissection.mirror D).model := by
  have hu : (D.tile i).Unreflected D.model := (Tri.unreflected_or_reflected _ _).resolve_right h
  simp only [Tri.Reflected, Tri.Unreflected, Erdos634.MirrorGauge.CongruentDissection.mirror_tile, Erdos634.MirrorGauge.CongruentDissection.mirror_model,
    Erdos634.MirrorGauge.Tri.det_mirror] at hu ⊢
  rcases (D.tile i).det_pos_or_neg with h1 | h1 <;> rcases D.model.det_pos_or_neg with h2 | h2 <;>
    simp_all [asymm h1, asymm h2]

/-- Reflected-orientation witness: a real `CongruentDissection 28` (28-tiling by `(2,3,4)` of `(12,14,16)` or its mirror
image) with a REFLECTED tile, satisfying the hypotheses of `theorem3_free`, and its conclusion. -/
theorem theorem3_free_reflected_witness : ∃ D : CongruentDissection 28, 3 * mA D 0 + 2 * mA D 1 = Real.pi ∧
    (¬ ∃ r : ℚ, mA D 0 = (r : ℝ) * Real.pi) ∧ (∃ i, (D.tile i).Reflected D.model) ∧
    ∃ c : DirCode, ∃ M1 M2 : ℤ, |M1| ≤ 28 ∧ |M2| ≤ 28 ∧ (2 : ℤ) ∣ M1 - 28 ∧ (2 : ℤ) ∣ M2 - 28 ∧
      D.target.flux c.Phi1 = M1 * (D.model.oppLen 0 + D.model.oppLen 1 + D.model.oppLen 2) ∧
      D.target.flux c.Phi2 = M2 * (D.model.oppLen 0 - D.model.oppLen 1 - D.model.oppLen 2) := by
  obtain ⟨D, h1, hirr, -⟩ := Erdos634.Draft.BeesonMap28c.lemma24_witness
  have key : ∀ D' : CongruentDissection 28, 3 * mA D' 0 + 2 * mA D' 1 = Real.pi → (¬ ∃ r : ℚ, mA D' 0 = (r : ℝ) * Real.pi) →
      (∃ i, (D'.tile i).Reflected D'.model) → ∃ D : CongruentDissection 28, 3 * mA D 0 + 2 * mA D 1 = Real.pi ∧
    (¬ ∃ r : ℚ, mA D 0 = (r : ℝ) * Real.pi) ∧ (∃ i, (D.tile i).Reflected D.model) ∧
    ∃ c : DirCode, ∃ M1 M2 : ℤ, |M1| ≤ 28 ∧ |M2| ≤ 28 ∧ (2 : ℤ) ∣ M1 - 28 ∧ (2 : ℤ) ∣ M2 - 28 ∧
      D.target.flux c.Phi1 = M1 * (D.model.oppLen 0 + D.model.oppLen 1 + D.model.oppLen 2) ∧
      D.target.flux c.Phi2 = M2 * (D.model.oppLen 0 - D.model.oppLen 1 - D.model.oppLen 2) :=
    fun D' h1' hirr' hr =>
      ⟨D', h1', hirr', hr, Erdos634.BeesonFan4.theorem3_free D' h1' rfl rfl rfl (Erdos634.BeesonFan4.inj_of_irr h1' rfl hirr')⟩
  by_cases h : (D.tile 0).Reflected D.model
  · exact key D h1 hirr ⟨0, h⟩
  · exact key (Erdos634.MirrorGauge.CongruentDissection.mirror D) h1 hirr ⟨0, mirror_tile_reflected D 0 h⟩

end Erdos634.Draft.BeesonMap32a

#print axioms Erdos634.Draft.BeesonMap32a.theorem3_free_reflected_witness
