import Mathlib
import Erdos634.Draft.BeesonMap27a
import Erdos634.Draft.BeesonMap22c
import Erdos634.Draft.BeesonMap19c

/-!
# Beeson map, batch 27b: T-T9 (Beeson Theorem 9) and T-C2 (Corollary 2) without the `ThreeTwoCase` hypothesis

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229v4, Lemma 11, Theorems 5, 6, 8, 9, Corollary 2, Lemma 26), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

Printed Theorem 9: `ABC` not similar to the tile `T`, tiled by copies of `T` with `3 alpha + 2 beta = pi`.  Then `T` is rational.
`BeesonMap22c.thm9_rational` assumed `ThreeTwoCase D` (the output of Lemma C, whose Lean proof is for prime `N = 3 (mod 4)` only).  Here the five shapes
come from Lemma 11 (`lemma11_h1unc`, Laczkovich 5.1 through `lemma1_unconditional`), so the only hypotheses are the printed ones: the real
`CongruentDissection N` (any `N`, reflections allowed), `3 alpha + 2 beta = pi`, the tile as `ThreeAlphaData`, and `ABC` not similar to the tile.
Corollary 2 (`rank L = 2`) is then `cor2_rank_two`.
-/

open scoped Classical

namespace Erdos634.Draft.BeesonMap27b

open Erdos634.Geometry Erdos634.BeesonColoring Erdos634.Draft.TheoremPConditional Erdos634.Draft.BeesonMap27a
open Erdos634.Geometry.Row14AnyLabel

/-- **Beeson Theorem 9 (`T-T9`), no `ThreeTwoCase` hypothesis.** -/
theorem t9 {N : ℕ} (D : CongruentDissection N) {α β a b c : ℝ} (hrel : 3 * α + 2 * β = Real.pi)
    (hd : D.model.ThreeAlphaData α β a b c)
    (hns : ¬ Triple3 (D.target.angleAt 0) (D.target.angleAt 1) (D.target.angleAt 2) α β (2 * α + β)) :
    ∃ s : ℚ, a = (s : ℝ) * c ∧ b = (1 - (s : ℝ) ^ 2) * c := by
  have hα := Erdos634.BeesonH1.lemma1_unconditional D hrel hd hns
  obtain ⟨hfive, -⟩ := lemma11_h1unc D hrel hd hns
  have hsh : TgtAngles D β β (3 * α) ∨ TgtAngles D (α + β) (α + β) α ∨ TgtAngles D (2 * α) β (α + β) ∨
      TgtAngles D (2 * α) α (2 * β) ∨ TgtAngles D α α (α + 2 * β) := by
    unfold FiveShapes at hfive
    rcases hfive with h | h | h | h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (tgt_swap23 (triple3_tgt D h)))))
    · exact Or.inl (tgt_swap23 (triple3_tgt D h))
    · exact Or.inr (Or.inl (tgt_swap23 (triple3_tgt D h)))
    · exact Or.inr (Or.inr (Or.inl (triple3_tgt D h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (triple3_tgt D h))))
  obtain ⟨σ, m0, o0, m1, o1, m2, o2⟩ := id hd
  have s01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have s20 : σ 2 ≠ σ 0 := σ.injective.ne (by decide)
  have s21 : σ 2 ≠ σ 1 := σ.injective.ne (by decide)
  rcases hsh with ⟨τ, t0, t1, t2⟩ | ⟨τ, t0, t1, t2⟩ | ⟨τ, t0, t1, t2⟩ | ⟨τ, t0, t1, t2⟩ | ⟨τ, t0, t1, t2⟩
  · obtain ⟨r, hr, hb⟩ := Row12.rational_any_label D hα hrel hd (τ.injective.ne (by decide : (0 : Fin 3) ≠ 1)) t0 t1
    exact ⟨r, hr, hb⟩
  · obtain ⟨r, hr, hb⟩ := Row13.rational_any_label D hα hrel hd (τ.injective.ne (by decide : (0 : Fin 3) ≠ 1)) t0 t1
    exact ⟨r, hr, hb⟩
  · obtain ⟨r, hr⟩ := Row14.rational_any_label D α β hα hrel s01 s20 s21 m0 m1
      (τ.injective.ne (by decide : (0 : Fin 3) ≠ 1)) t0 t1
    rw [o0, o2] at hr
    exact ⟨r, hr, Rows11_13AnyLabel.b_of_rational hrel hd hr⟩
  · obtain ⟨r, hr, -⟩ := Row15.rational_any_label D α β hα hrel s01 s20 s21 m0 m1
      (τ.injective.ne (by decide : (0 : Fin 3) ≠ 1)) t0 t1
    rw [o0, o2] at hr
    exact ⟨r, hr, Rows11_13AnyLabel.b_of_rational hrel hd hr⟩
  · obtain ⟨r, hr, hb⟩ := Row11.rational_any_label D hα hrel hd (τ.injective.ne (by decide : (0 : Fin 3) ≠ 1)) t0 t1
    exact ⟨r, hr, hb⟩

/-- **Beeson Corollary 2 (`T-C2`)** under the printed Theorem 9 hypotheses: `rank L = 2`, i.e. `dim_Q span {a,b,c} = 1`. -/
theorem cor2 {N : ℕ} (D : CongruentDissection N) {α β a b c : ℝ} (hrel : 3 * α + 2 * β = Real.pi)
    (hd : D.model.ThreeAlphaData α β a b c)
    (hns : ¬ Triple3 (D.target.angleAt 0) (D.target.angleAt 1) (D.target.angleAt 2) α β (2 * α + β)) :
    Module.finrank ℤ (Erdos634.BeesonCol6.relLat a b c) = 2 ∧
      Module.finrank ℚ (Submodule.span ℚ ({a, b, c} : Set ℝ)) = 1 := by
  obtain ⟨s, hs1, hs2⟩ := t9 D hrel hd hns
  obtain ⟨σ, -, o0, -, o1, -, o2⟩ := id hd
  have ha : 0 < a := o0 ▸ D.model.oppLen_pos _
  have hb : 0 < b := o1 ▸ D.model.oppLen_pos _
  have hc : 0 < c := o2 ▸ D.model.oppLen_pos _
  have h1s : (1 - (s : ℝ) ^ 2) ≠ 0 := by
    intro h; rw [h, zero_mul] at hs2; exact hb.ne' hs2
  refine Erdos634.Draft.BeesonMap19c.cor2_rank_two ha hb hc ⟨⟨s, ?_⟩, ⟨1 - s ^ 2, ?_⟩, ⟨s / (1 - s ^ 2), ?_⟩⟩
  · rw [hs1]; field_simp
  · rw [hs2]; push_cast; field_simp
  · rw [hs1, hs2]; push_cast; field_simp

/-- Witness: the hypotheses (without any prime restriction) hold on the 77-tiling, and the conclusions are checked on the 44-tiling's data elsewhere
(`BeesonMap22c.thm9_rational_44`); here `t9` applies to the 77-tiling (tile `(2,3,4)`, target `(2 alpha, alpha, 2 beta)`). -/
theorem t9_wit :
    ∃ D : CongruentDissection 77, ∃ α β a b c : ℝ, 3 * α + 2 * β = Real.pi ∧ D.model.ThreeAlphaData α β a b c ∧
      (¬ Triple3 (D.target.angleAt 0) (D.target.angleAt 1) (D.target.angleAt 2) α β (2 * α + β)) ∧
      ∃ s : ℚ, a = (s : ℝ) * c ∧ b = (1 - (s : ℝ) ^ 2) * c := by
  obtain ⟨D, α, β, a, b, c, h1, h2, h3, -, -⟩ := t16_wit
  exact ⟨D, α, β, a, b, c, h1, h2, h3, t9 D h1 h2 h3⟩

end Erdos634.Draft.BeesonMap27b

#print axioms Erdos634.Draft.BeesonMap27b.t9
#print axioms Erdos634.Draft.BeesonMap27b.cor2
#print axioms Erdos634.Draft.BeesonMap27b.t9_wit
