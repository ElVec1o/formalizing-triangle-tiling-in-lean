import Mathlib
import Erdos634.Draft.BRPFG

/-!
# BRPF H: wiring of the remaining leaves of the paper chain: Table 3 lines 2, 3, 4 and the Group 2 shapes (Theorems 19-22)

NOTE, UNAUDITED.  Credit: Michael Beeson and Rosu (arXiv 2607.23453 v3, Cor. 8, Thms 19-22), Beeson, Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
Formalization debt, not progress on the /goal outcomes.

The Group 2 leaves use the project's Lean closers of `TheoremPConditional` (`F1FreeProof`, `R8F2to4Bridge`, `ThmIsoFull`: they take `TwoPiThreeData alpha a b c` with REAL `a b c`, no integer scale),
which cover the four printed shapes of Theorems 19-22 and the isosceles ones.  The printed formulas `N = 3 lam^2 (a+2b)(a+b)` etc. (`BeesonMap23a.thm19..22`, integer scale) are NOT used here.
Line 2 uses `Row3.RP` (right tile) or, for a commensurable tile, `LemmaSAll.r0c`; line 3 uses `Row4.not_prime_any_label`; line 4 uses `ThmIsoFull.thmIso`.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.TilePlacement Erdos634.Draft.TheoremPConditional Erdos634.Draft.LaczFormal Erdos634.Draft.BRPFF

namespace Erdos634.Draft.BRPFH

theorem model_sum_perm {N : ℕ} (D : CongruentDissection N) (σ : Equiv.Perm (Fin 3)) :
    D.model.angleAt (σ 0) + D.model.angleAt (σ 1) + D.model.angleAt (σ 2) = Real.pi := by
  have h := angleAt_sum D.model
  have e : ∑ i : Fin 3, D.model.angleAt (σ i) = ∑ i : Fin 3, D.model.angleAt i :=
    Equiv.sum_comp σ (fun i => D.model.angleAt i)
  simp only [Fin.sum_univ_three] at e
  linarith

theorem tile_twoPiThree {N : ℕ} {D : CongruentDissection N} {α β : ℝ} (h : TileAngles D α β (2 * Real.pi / 3)) :
    β = Real.pi / 3 - α ∧ ∃ a b c : ℝ, D.model.TwoPiThreeData α a b c := by
  obtain ⟨σ, h0, h1, h2⟩ := h
  have hs := model_sum_perm D σ
  have hβ : β = Real.pi / 3 - α := by rw [h0, h1, h2] at hs; linarith
  exact ⟨hβ, _, _, _, σ, h0, rfl, by rw [h1, hβ], rfl, h2, rfl⟩

private theorem g2_common {N : ℕ} (D : CongruentDissection N) (α β : ℝ) (hα : IrrPi α) (h3 : 3 * α + 3 * β = Real.pi)
    (ht : TileAngles D α β (2 * Real.pi / 3)) :
    β = Real.pi / 3 - α ∧ ∃ a b c : ℝ, D.model.TwoPiThreeData α a b c := tile_twoPiThree ht

theorem leaf_g2a (N : ℕ) (D : CongruentDissection N) (α β : ℝ) (hα : IrrPi α) (h3 : 3 * α + 3 * β = Real.pi)
    (ht : TileAngles D α β (2 * Real.pi / 3)) (hg : TgtAngles D α (2 * α) (3 * β)) : Excl N := by
  intro hN h4 h3'
  obtain ⟨hβ, a, b, c, hd⟩ := tile_twoPiThree ht
  subst hβ
  exact Erdos634.Draft.R8F2to4Bridge.r8_reduction_statement N D hN h4 h3' α a b c hα hd (Or.inr (Or.inl hg))

theorem leaf_g2b (N : ℕ) (D : CongruentDissection N) (α β : ℝ) (hα : IrrPi α) (h3 : 3 * α + 3 * β = Real.pi)
    (ht : TileAngles D α β (2 * Real.pi / 3)) (hg : TgtAngles D α (2 * β) (2 * α + β)) : Excl N := by
  intro hN h4 h3'
  obtain ⟨hβ, a, b, c, hd⟩ := tile_twoPiThree ht
  subst hβ
  exact Erdos634.Draft.R8F2to4Bridge.r8_reduction_statement N D hN h4 h3' α a b c hα hd
    (Or.inr (Or.inr (Or.inr (Or.inl hg))))

theorem leaf_g2c (N : ℕ) (D : CongruentDissection N) (α β : ℝ) (hα : IrrPi α) (h3 : 3 * α + 3 * β = Real.pi)
    (ht : TileAngles D α β (2 * Real.pi / 3)) (hg : TgtAngles D α (α + β) (α + 2 * β)) : Excl N := by
  intro hN h4 h3'
  obtain ⟨hβ, a, b, c, hd⟩ := tile_twoPiThree ht
  subst hβ
  exact Erdos634.Draft.F1FreeProof.f1_free_statement N D hN h4 h3' α a b c hα hd (Or.inl hg)

theorem leaf_g2d (N : ℕ) (D : CongruentDissection N) (α β : ℝ) (hα : IrrPi α) (h3 : 3 * α + 3 * β = Real.pi)
    (ht : TileAngles D α β (2 * Real.pi / 3)) (hg : TgtAngles D (2 * α) (2 * β) (α + β)) : Excl N := by
  intro hN h4 h3'
  obtain ⟨hβ, a, b, c, hd⟩ := tile_twoPiThree ht
  subst hβ
  exact Erdos634.Draft.R8F2to4Bridge.r8_reduction_statement N D hN h4 h3' α a b c hα hd (Or.inl hg)

theorem leaf_iso4 (N : ℕ) (D : CongruentDissection N) (α β : ℝ) (hα : IrrPi α)
    (ht : TileAngles D α β (2 * Real.pi / 3)) (hg : TgtAngles D α α (Real.pi - 2 * α)) : Excl N := by
  intro hN h4 h3'
  obtain ⟨hβ, a, b, c, hd⟩ := tile_twoPiThree ht
  have hg' : TgtAngles D α α (α + 3 * (Real.pi / 3 - α)) := by
    have : α + 3 * (Real.pi / 3 - α) = Real.pi - 2 * α := by ring
    rw [this]; exact hg
  exact Erdos634.Draft.ThmIsoFull.thmIso N D hN h4 h3' α a b c hα hd (Or.inl hg')

theorem leaf_iso3 (N : ℕ) (D : CongruentDissection N) (α β : ℝ) (hα : IrrPi α)
    (ht : TileAngles D α β (2 * α)) (hg : TgtAngles D α α (Real.pi - 2 * α)) : Excl N := by
  intro hN h4 h3'
  obtain ⟨σ, h0, h1, h2⟩ := ht
  have hs := model_sum_perm D σ
  have hβ : β = Real.pi - 3 * α := by rw [h0, h1, h2] at hs; linarith
  obtain ⟨τ, t0, t1, -⟩ := hg
  exact Row4.not_prime_any_label D hα ⟨σ, h0, rfl, by rw [h1, hβ], rfl, h2, rfl⟩
    (τ.injective.ne (by decide : (0 : Fin 3) ≠ 1)) t0 t1 hN

theorem leaf_iso2 (N : ℕ) (D : CongruentDissection N) (α β : ℝ)
    (ht : TileAngles D α β (Real.pi / 2)) (hg : TgtAngles D β β (2 * α)) : Excl N := by
  intro hN h4 h3'
  obtain ⟨σ, h0, h1, h2⟩ := ht
  have hs := model_sum_perm D σ
  have hβ : β = Real.pi / 2 - α := by rw [h0, h1, h2] at hs; linarith
  have hpos := fun k => Erdos634.MarchFlank.cornerAngle_pos D.model k
  have hα0 : 0 < α := by rw [← h0]; exact hpos _
  have hβ0 : 0 < β := by rw [← h1]; exact hpos _
  by_cases hirr : IrrPi α
  · obtain ⟨τ, t0, t1, -⟩ := hg
    obtain ⟨m, hm⟩ := Row3.RP.row3_RP_even_any_label D hα0 (by linarith)
      (fun ⟨q, hq⟩ => hirr ⟨q, by have h := hq.symm; rw [div_eq_iff Real.pi_pos.ne'] at h; exact h⟩)
      (p := σ 0) (q := σ 2) (σ.injective.ne (by decide)) h0 h2 (γ := β) (Or.inr hβ)
      (τ.injective.ne (by decide : (0 : Fin 3) ≠ 1)) t0 t1
    omega
  · -- alpha rational: the whole tile is commensurable
    apply LemmaSAll.r0c D _ hN h4 h3'
    intro k
    obtain ⟨q, hq⟩ : ∃ q : ℚ, α = (q : ℝ) * Real.pi := by
      by_contra hc; exact hirr fun ⟨r, hr⟩ => hc ⟨r, hr⟩
    obtain ⟨j, rfl⟩ := σ.surjective k
    obtain hj | hj | hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    · subst hj; exact ⟨q, by rw [h0, hq]⟩
    · subst hj; exact ⟨1 / 2 - q, by rw [h1, hβ, hq]; push_cast; ring⟩
    · subst hj; exact ⟨1 / 2, by rw [h2]; push_cast; ring⟩

/-- **The remaining leaves are all discharged**: `RemLeaves` holds (no hypotheses). -/
theorem rem_leaves : Erdos634.Draft.BRPFG.RemLeaves :=
  ⟨fun N D α β ht hg => leaf_iso2 N D α β ht hg, fun N D α β hα ht hg => leaf_iso3 N D α β hα ht hg,
   fun N D α β hα ht hg => leaf_iso4 N D α β hα ht hg,
   fun N D α β hα h3 ht hg => leaf_g2a N D α β hα h3 ht hg, fun N D α β hα h3 ht hg => leaf_g2b N D α β hα h3 ht hg,
   fun N D α β hα h3 ht hg => leaf_g2c N D α β hα h3 ht hg, fun N D α β hα h3 ht hg => leaf_g2d N D α β hα h3 ht hg⟩

/-- **The paper chain relative to the four cited Laczkovich inputs only** (all 13 leaves discharged). -/
theorem prime_tilings_paper_chain_cited (c3 : CitedThm3) (c4 : CitedThm4) (c7 : CitedThm7c) (c9 : CitedThm9)
    (N : ℕ) (D : CongruentDissection N) : Excl N :=
  Erdos634.Draft.BRPFG.prime_tilings_paper_chain_g c3 c4 c7 c9 rem_leaves N D

theorem prime_tilings_paper_main_cited (c3 : CitedThm3) (c4 : CitedThm4) (c7 : CitedThm7c) (c9 : CitedThm9)
    {N : ℕ} (hN : N.Prime) : Nonempty (CongruentDissection N) ↔ (N = 2 ∨ N = 3 ∨ N % 4 = 1) :=
  paper_chain_implies_main (prime_tilings_paper_chain_cited c3 c4 c7 c9) hN

end Erdos634.Draft.BRPFH

#print axioms Erdos634.Draft.BRPFH.rem_leaves
#print axioms Erdos634.Draft.BRPFH.prime_tilings_paper_main_cited
