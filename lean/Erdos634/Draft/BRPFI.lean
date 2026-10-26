import Mathlib
import Erdos634.Draft.BRPFH
import Erdos634.Draft.LemmaCFinal
import Erdos634.Draft.LemmaPProof
import Erdos634.Draft.LaczFormalL2b
import Erdos634.Draft.TheoremP6
import Erdos634.Draft.LemmaSAll

/-!
# BRPF I (W2): the Group 1 / Group 2 split of Laczkovich's Theorem 4.1 (printed Theorem 9), for prime `N = 3 (mod 4)`, DISCHARGED from Lemma C and Lemma P

NOTE, UNAUDITED.  Credit: Laczkovich (DM 140, Thm 4.1), Michael Beeson and Rosu (Thm 9 as a corollary), Beeson-Zhang, Bonfioli, Paliy, Herdt.
Formalization debt, not progress on the /goal outcomes.

`LemmaCFinal.lemmaCStatement` (Lean, from `lacz51_all`, `LaczFormal` and the tile-type classification) gives, for a tile with an irrational angle and a target not similar to it, one of five tile types:
right, `gamma = 2 alpha`, a `pi/3` angle, `2 pi/3`, `3 alpha + 2 beta = pi`, each with its listed target shapes.  For a NON-isosceles target the right, `2 alpha` and isosceles shapes are impossible,
the `pi/3` tile gives an equilateral target by Lemma P (`LemmaPProof.lemmaPStatement`, prime `N = 3 (mod 4)`; this is why `CitedThm9` carries the primality hypotheses), and the rest are the
printed Group 1 / Group 2 shapes (with `alpha`, `beta` interchanged where the printed text says "after possibly interchanging").
-/

open scoped Classical
open Erdos634.Geometry Erdos634.Draft.TheoremPConditional Erdos634.Draft.LaczFormal Erdos634.Draft.BRPFF

namespace Erdos634.Draft.BRPFI

theorem isoT_of_tgt {N : ℕ} {D : CongruentDissection N} {x z : ℝ} (h : TgtAngles D x x z) : IsoT D := by
  obtain ⟨σ, h0, h1, -⟩ := h
  exact ⟨σ 0, σ 1, σ.injective.ne (by decide), h0.trans h1.symm⟩

theorem tgt_congr {N : ℕ} {D : CongruentDissection N} {x y z x' y' z' : ℝ} (h : TgtAngles D x y z)
    (hx : x = x') (hy : y = y') (hz : z = z') : TgtAngles D x' y' z' := by
  subst hx hy hz; exact h

theorem tile_swap {N : ℕ} {D : CongruentDissection N} {x y z : ℝ} (h : TileAngles D x y z) : TileAngles D y x z := h.swap

theorem tile_of_twoPiThree {N : ℕ} {D : CongruentDissection N} {α a b c : ℝ} (h : D.model.TwoPiThreeData α a b c) :
    TileAngles D α (Real.pi / 3 - α) (2 * Real.pi / 3) := by
  obtain ⟨σ, h0, -, h1, -, h2, -⟩ := h
  exact ⟨σ, h0, h1, h2⟩

theorem tile_of_threeAlpha {N : ℕ} {D : CongruentDissection N} {α β a b c : ℝ} (h : D.model.ThreeAlphaData α β a b c) :
    TileAngles D α β (2 * α + β) := by
  obtain ⟨σ, h0, -, h1, -, h2, -⟩ := h
  exact ⟨σ, h0, h1, h2⟩

/-- **Printed Theorem 9 (restricted to prime `N = 3 (mod 4)`), proved.** -/
theorem citedThm9 : CitedThm9 := by
  intro N D hN h4 h3 hI hirr
  by_cases hS : SimilarTM D
  · exact Or.inl hS
  rcases Erdos634.Draft.LemmaCFinal.lemmaCStatement N D hN h4 h3 hirr hS with hR | hT | hS' | hTP | h32
  · exfalso
    obtain ⟨α, -, -, -, -, γ, -, i, j, hij, hi, hj⟩ := hR
    exact hI ⟨i, j, hij, hi.trans hj.symm⟩
  · exfalso
    obtain ⟨α, a, b, c, -, -, i, j, hij, hi, hj⟩ := hT
    exact hI ⟨i, j, hij, hi.trans hj.symm⟩
  · exfalso
    obtain ⟨α, a, b, c, hα, hd⟩ := hS'
    have hE := Erdos634.Draft.LemmaPProof.lemmaPStatement N D hN h4 h3 α a b c hα hd hS
    exact hI ⟨0, 1, by decide, (hE 0).trans (hE 1).symm⟩
  · obtain ⟨α, a, b, c, hα, hd, hsh⟩ := hTP
    have ht := tile_of_twoPiThree hd
    have h33 : 3 * α + 3 * (Real.pi / 3 - α) = Real.pi := by ring
    have h33' : 3 * (Real.pi / 3 - α) + 3 * α = Real.pi := by ring
    rcases hsh with hE | hiso | hF1 | hF2
    · exact absurd ⟨0, 1, by decide, (hE 0).trans (hE 1).symm⟩ hI
    · exfalso
      rcases hiso with h | h
      · exact hI (isoT_of_tgt h)
      · exact hI (isoT_of_tgt h)
    · refine Or.inr (Or.inr ?_)
      rcases hF1 with h | h
      · exact ⟨α, Real.pi / 3 - α, h33, ht, Or.inr (Or.inr (Or.inl h))⟩
      · refine ⟨Real.pi / 3 - α, α, h33', tile_swap ht, Or.inr (Or.inr (Or.inl ?_))⟩
        exact tgt_congr h rfl (by ring) (by ring)
    · refine Or.inr (Or.inr ?_)
      rcases hF2 with h | h | h | h | h
      · exact ⟨α, Real.pi / 3 - α, h33, ht, Or.inr (Or.inr (Or.inr h))⟩
      · exact ⟨α, Real.pi / 3 - α, h33, ht, Or.inl h⟩
      · exact ⟨Real.pi / 3 - α, α, h33', tile_swap ht, Or.inl h⟩
      · exact ⟨α, Real.pi / 3 - α, h33, ht, Or.inr (Or.inl h)⟩
      · refine ⟨Real.pi / 3 - α, α, h33', tile_swap ht, Or.inr (Or.inl ?_)⟩
        exact tgt_congr h rfl rfl (by ring)
  · obtain ⟨α, β, a, b, c, hα, hrel, hd, hsh⟩ := h32
    have ht := tile_of_threeAlpha hd
    rcases hsh with h | h | h | h | h
    · exact absurd (isoT_of_tgt h) hI
    · exact absurd (isoT_of_tgt h) hI
    · exact Or.inr (Or.inl ⟨α, β, hrel, ht, Or.inr h⟩)
    · exact Or.inr (Or.inl ⟨α, β, hrel, ht, Or.inl (Erdos634.Draft.BRPFG.tgt_swap h)⟩)
    · exact absurd (isoT_of_tgt h) hI

theorem citedThm3 : CitedThm3 := fun N D hN h4 h3 _ => Erdos634.Draft.TheoremP6.theoremP_6 N D hN h4 h3

theorem citedThm4 : CitedThm4 := by
  intro N D hN h4 h3 hc hcase
  exfalso
  have hne : ¬ Equilateral D := by
    intro hE
    rcases hcase with h | ⟨hIso, k, hk⟩
    · exact h ⟨0, 1, by decide, (hE 0).trans (hE 1).symm⟩
    · have := hE k; rw [hk] at this; linarith [Real.pi_pos]
  have hm := lemma1b D hne hc
  exact Erdos634.LemmaSAll.r0c D ((commAngles_iff _).mp hm) hN h4 h3

theorem citedThm7c : CitedThm7c := by
  intro N D hN h4 h3 _ _ hc
  exact (Erdos634.LemmaSAll.r0c D ((commAngles_iff _).mp hc) hN h4 h3).elim

/-- **The paper's chain, hypothesis-free** (all four cited inputs proved in their prime-restricted form). -/
theorem prime_tilings_paper_main_unconditional {N : ℕ} (hN : N.Prime) :
    Nonempty (CongruentDissection N) ↔ (N = 2 ∨ N = 3 ∨ N % 4 = 1) :=
  Erdos634.Draft.BRPFH.prime_tilings_paper_main_cited citedThm3 citedThm4 citedThm7c citedThm9 hN

/-- **The final theorem, relative to the three remaining cited inputs** (Theorems 3, 4, 7c). -/
theorem prime_tilings_paper_main_cited3 (c3 : CitedThm3) (c4 : CitedThm4) (c7 : CitedThm7c)
    {N : ℕ} (hN : N.Prime) : Nonempty (CongruentDissection N) ↔ (N = 2 ∨ N = 3 ∨ N % 4 = 1) :=
  Erdos634.Draft.BRPFH.prime_tilings_paper_main_cited c3 c4 c7 citedThm9 hN

end Erdos634.Draft.BRPFI

#print axioms Erdos634.Draft.BRPFI.citedThm9
#print axioms Erdos634.Draft.BRPFI.citedThm4
#print axioms Erdos634.Draft.BRPFI.citedThm7c
#print axioms Erdos634.Draft.BRPFI.prime_tilings_paper_main_unconditional
#print axioms Erdos634.Draft.BRPFI.prime_tilings_paper_main_cited3
