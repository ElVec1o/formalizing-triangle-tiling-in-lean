import Mathlib
import Erdos634.Draft.BRPFF
import Erdos634.Draft.TheoremP6
import Erdos634.Draft.BeesonMap31e

/-!
# BRPF G: wiring of the `3 alpha + 2 beta = pi` leaves of the paper chain (Table 3 lines 5, 6, 7; Group 1 shapes (alpha, 2alpha, 2beta) and (2alpha, beta, alpha+beta))

NOTE, UNAUDITED.  Credit: Michael Beeson and Rosu (arXiv 2607.23453 v3), Beeson (1206.2229v4), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
Formalization debt, not progress on the /goal outcomes.

`tile_threeAlpha`: `TileAngles D alpha beta (2 alpha + beta)` is a `ThreeAlphaData` placement.  `excl32`: for a tile with `3 alpha + 2 beta = pi`, `alpha not in Q pi`, and a target of one of the
five listed shapes, no prime `N = 3 (mod 4)`, `N > 3`: this is the `h32` branch of `TheoremPConditional.theoremP_conditional` (rationality `Row11..Row15.rational_any_label`, then
`scaleBaseBeta` + `not_baseBetaTiled` (= Theorem 37 route), `rMinus4`, `rwStatement`, `raStatement`, `Row11.prime_excluded_any_label`), extracted as a stand-alone theorem.
The leaves: `leaf_iso5`, `leaf_iso6`, `leaf_iso7`, `leaf_g1a`, `leaf_g1b`.  `leaf_g1b_paper`: the triquadratic shape by the PAPER route (`BRPFA.r_t41_v3`, N not squarefree).
-/

open scoped Classical
open Erdos634.Geometry Erdos634.TilePlacement Erdos634.Draft.TheoremPConditional Erdos634.Draft.LaczFormal Erdos634.BaseBetaTargetCoord

namespace Erdos634.Draft.BRPFG

theorem tgt_swap {N : ℕ} {D : CongruentDissection N} {x y z : ℝ} (h : TgtAngles D x y z) : TgtAngles D y x z := by
  obtain ⟨σ, h0, h1, h2⟩ := h
  refine ⟨(Equiv.swap (0 : Fin 3) 1).trans σ, ?_, ?_, ?_⟩ <;> simpa [Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1)] using
    (by assumption : _)

theorem tile_threeAlpha {N : ℕ} {D : CongruentDissection N} {α β : ℝ} (h : TileAngles D α β (2 * α + β)) :
    ∃ a b c : ℝ, D.model.ThreeAlphaData α β a b c := by
  obtain ⟨σ, h0, h1, h2⟩ := h
  exact ⟨_, _, _, σ, h0, rfl, h1, rfl, h2, rfl⟩

theorem excl32 (N : ℕ) (D : CongruentDissection N) (hN : N.Prime) (h4 : N % 4 = 3) (h3 : 3 < N)
    {α β a b c : ℝ} (hα : IrrPi α) (hrel : 3 * α + 2 * β = Real.pi) (hd : D.model.ThreeAlphaData α β a b c)
    (hsh : TgtAngles D β β (3 * α) ∨ TgtAngles D (α + β) (α + β) α ∨ TgtAngles D (2 * α) β (α + β) ∨
      TgtAngles D (2 * α) α (2 * β) ∨ TgtAngles D α α (α + 2 * β)) : False := by
  obtain ⟨σ, m0, o0, m1, o1, m2, o2⟩ := id hd
  have s01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have s20 : σ 2 ≠ σ 0 := σ.injective.ne (by decide)
  have s21 : σ 2 ≠ σ 1 := σ.injective.ne (by decide)
  rcases hsh with ⟨τ, t0, t1, t2⟩ | ⟨τ, t0, t1, t2⟩ | ⟨τ, t0, t1, t2⟩ | ⟨τ, t0, t1, t2⟩ | ⟨τ, t0, t1, t2⟩
  · obtain ⟨r, hr, hb⟩ := Row12.rational_any_label D hα hrel hd
      (τ.injective.ne (by decide : (0 : Fin 3) ≠ 1)) t0 t1
    exact not_baseBetaTiled (Erdos634.Draft.ScaleBaseBetaFull.scaleBaseBeta N D hN h4 h3 α β a b c r hα hrel hd hr hb ⟨τ, t0, t1, t2⟩)
  · obtain ⟨r, hr, hb⟩ := Row13.rational_any_label D hα hrel hd
      (τ.injective.ne (by decide : (0 : Fin 3) ≠ 1)) t0 t1
    exact not_baseBetaTiled (Erdos634.Draft.RAStatementProof.raStatement N D hN h4 h3 α β a b c r hα hrel hd hr hb ⟨τ, t0, t1, t2⟩)
  · obtain ⟨r, hr⟩ := Row14.rational_any_label D α β hα hrel s01 s20 s21 m0 m1
      (τ.injective.ne (by decide : (0 : Fin 3) ≠ 1)) t0 t1
    rw [o0, o2] at hr
    exact not_baseBetaTiled (Erdos634.Draft.RWStatementProof.rwStatement N D hN h4 h3 α β a b c r hα hrel hd hr
      (Rows11_13AnyLabel.b_of_rational hrel hd hr) ⟨τ, t0, t1, t2⟩)
  · obtain ⟨r, hr, -⟩ := Row15.rational_any_label D α β hα hrel s01 s20 s21 m0 m1
      (τ.injective.ne (by decide : (0 : Fin 3) ≠ 1)) t0 t1
    rw [o0, o2] at hr
    exact Erdos634.Geometry.rMinus4 N D hN h4 h3 α β a b c r hα hrel hd hr
      (Rows11_13AnyLabel.b_of_rational hrel hd hr) ⟨τ, t0, t1, t2⟩
  · exact Row11.prime_excluded_any_label D hα hrel hd
      (τ.injective.ne (by decide : (0 : Fin 3) ≠ 1)) t0 t1 hN

open Erdos634.Draft.BRPFF

theorem leaf_iso5 (N : ℕ) (D : CongruentDissection N) (α β : ℝ) (hα : IrrPi α) (h3 : 3 * α + 2 * β = Real.pi)
    (ht : TileAngles D α β (2 * α + β)) (hg : TgtAngles D α α (α + 2 * β)) : Excl N := by
  intro hN h4 h3'
  obtain ⟨a, b, c, hd⟩ := tile_threeAlpha ht
  exact excl32 N D hN h4 h3' hα h3 hd (Or.inr (Or.inr (Or.inr (Or.inr hg))))

theorem leaf_iso6 (N : ℕ) (D : CongruentDissection N) (α β : ℝ) (hα : IrrPi α) (h3 : 3 * α + 2 * β = Real.pi)
    (ht : TileAngles D α β (2 * α + β)) (hg : TgtAngles D β β (3 * α)) : Excl N := by
  intro hN h4 h3'
  obtain ⟨a, b, c, hd⟩ := tile_threeAlpha ht
  exact excl32 N D hN h4 h3' hα h3 hd (Or.inl hg)

theorem leaf_iso7 (N : ℕ) (D : CongruentDissection N) (α β : ℝ) (hα : IrrPi α) (h3 : 3 * α + 2 * β = Real.pi)
    (ht : TileAngles D α β (2 * α + β)) (hg : TgtAngles D (α + β) (α + β) α) : Excl N := by
  intro hN h4 h3'
  obtain ⟨a, b, c, hd⟩ := tile_threeAlpha ht
  exact excl32 N D hN h4 h3' hα h3 hd (Or.inr (Or.inl hg))

theorem leaf_g1b (N : ℕ) (D : CongruentDissection N) (α β : ℝ) (hα : IrrPi α) (h3 : 3 * α + 2 * β = Real.pi)
    (ht : TileAngles D α β (2 * α + β)) (hg : TgtAngles D (2 * α) β (α + β)) : Excl N := by
  intro hN h4 h3'
  obtain ⟨a, b, c, hd⟩ := tile_threeAlpha ht
  exact excl32 N D hN h4 h3' hα h3 hd (Or.inr (Or.inr (Or.inl hg)))

theorem leaf_g1a (N : ℕ) (D : CongruentDissection N) (α β : ℝ) (hα : IrrPi α) (h3 : 3 * α + 2 * β = Real.pi)
    (ht : TileAngles D α β (2 * α + β)) (hg : TgtAngles D α (2 * α) (2 * β)) : Excl N := by
  intro hN h4 h3'
  obtain ⟨a, b, c, hd⟩ := tile_threeAlpha ht
  exact excl32 N D hN h4 h3' hα h3 hd (Or.inr (Or.inr (Or.inr (Or.inl (tgt_swap hg)))))

/-- the leaves still hypotheses after W3 group 1 -/
structure RemLeaves : Prop where
  iso2 : ∀ (N : ℕ) (D : CongruentDissection N) (α β : ℝ), TileAngles D α β (Real.pi / 2) → TgtAngles D β β (2 * α) → Excl N
  iso3 : ∀ (N : ℕ) (D : CongruentDissection N) (α β : ℝ), IrrPi α → TileAngles D α β (2 * α) → TgtAngles D α α (Real.pi - 2 * α) → Excl N
  iso4 : ∀ (N : ℕ) (D : CongruentDissection N) (α β : ℝ), IrrPi α → TileAngles D α β (2 * Real.pi / 3) → TgtAngles D α α (Real.pi - 2 * α) → Excl N
  g2a : ∀ (N : ℕ) (D : CongruentDissection N) (α β : ℝ), IrrPi α → 3 * α + 3 * β = Real.pi → TileAngles D α β (2 * Real.pi / 3) →
    TgtAngles D α (2 * α) (3 * β) → Excl N
  g2b : ∀ (N : ℕ) (D : CongruentDissection N) (α β : ℝ), IrrPi α → 3 * α + 3 * β = Real.pi → TileAngles D α β (2 * Real.pi / 3) →
    TgtAngles D α (2 * β) (2 * α + β) → Excl N
  g2c : ∀ (N : ℕ) (D : CongruentDissection N) (α β : ℝ), IrrPi α → 3 * α + 3 * β = Real.pi → TileAngles D α β (2 * Real.pi / 3) →
    TgtAngles D α (α + β) (α + 2 * β) → Excl N
  g2d : ∀ (N : ℕ) (D : CongruentDissection N) (α β : ℝ), IrrPi α → 3 * α + 3 * β = Real.pi → TileAngles D α β (2 * Real.pi / 3) →
    TgtAngles D (2 * α) (2 * β) (α + β) → Excl N

/-- the full `Leaves` from the remaining ones: reptile, lines 5-7, Group 1 are now DISCHARGED -/
theorem leaves_of_rem (R : RemLeaves) : Leaves :=
  ⟨fun N D hs => reptile_leaf N D hs, R.iso2, R.iso3, R.iso4, leaf_iso5, leaf_iso6, leaf_iso7, leaf_g1a, leaf_g1b,
    R.g2a, R.g2b, R.g2c, R.g2d⟩

theorem prime_tilings_paper_chain_g (c3 : CitedThm3) (c4 : CitedThm4) (c7 : CitedThm7c) (c9 : CitedThm9) (R : RemLeaves)
    (N : ℕ) (D : CongruentDissection N) : Excl N :=
  prime_tilings_paper_chain c3 c4 c7 c9 (leaves_of_rem R) N D

/-- **Theorem 37 (paper route) for the base-beta family**: no member's unit `Delta_1(e,f)` is tiled by `T(e,f)`, from `BeesonMap31c.thm37_j1`
(equivalent to the project's `not_baseBetaTiled = basebeta_full_unc`, which is a different proof). -/
theorem not_baseBetaTiled_paper : ¬ BaseBetaTiled := by
  rintro ⟨e, f, he, hef, hco, N', D', ht, h0, h1, h2⟩
  obtain ⟨g, σ, hg⟩ := ht
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hefR : (e : ℝ) < f := by exact_mod_cast hef
  have hd : ∀ a b : Fin 3, dist (D'.target.pts a) (D'.target.pts b) =
      dist ((baseBetaTarget (e : ℝ) f heR hefR).pts (σ a)) ((baseBetaTarget (e : ℝ) f heR hefR).pts (σ b)) := by
    intro a b
    have := g.dist_eq (D'.target.pts a) (D'.target.pts b)
    rw [hg a, hg b] at this
    exact this.symm
  have e01 : dist ((baseBetaTarget (e : ℝ) f heR hefR).pts 0) ((baseBetaTarget (e : ℝ) f heR hefR).pts 1) = e * (3 * (f : ℝ) ^ 2 - e ^ 2) :=
    baseBetaTarget_dist_base heR hefR
  have e02 := baseBetaTarget_dist_leg₀ heR hefR
  have e12 := baseBetaTarget_dist_leg₁ heR hefR
  have hs : ∀ i, σ (σ.symm i) = i := fun i => by simp
  refine Erdos634.BeesonMap31c.thm37_j1 f e he hef hco D' σ.symm ?_ ?_ ?_ ?_
  · rw [hd, hs, hs]; exact e12
  · rw [hd, hs, hs, dist_comm]; exact e02
  · rw [hd, hs, hs]; exact e01
  · refine ⟨1, ?_, ?_, ?_⟩
    · simpa [sideOpp] using h0
    · simpa [sideOpp] using h1
    · simpa [sideOpp] using h2

/-- **iso-beta leaf by the PAPER route**: rationality of the tile (Row 12), scaling to `Delta_1(e,f)` (`scaleBaseBeta`: `N = j^2 (3f^2-e^2)`, `j = 1` at prime `N`), and
Theorem 37 (`BeesonMap31c.thm37_j1` via `not_baseBetaTiled_paper`). -/
theorem leaf_iso6_paper (N : ℕ) (D : CongruentDissection N) (α β : ℝ) (hα : IrrPi α) (h3 : 3 * α + 2 * β = Real.pi)
    (ht : TileAngles D α β (2 * α + β)) (hg : TgtAngles D β β (3 * α)) : Excl N := by
  intro hN h4 h3'
  obtain ⟨a, b, c, hd⟩ := tile_threeAlpha ht
  obtain ⟨τ, t0, t1, t2⟩ := hg
  obtain ⟨r, hr, hb⟩ := Row12.rational_any_label D hα h3 hd (τ.injective.ne (by decide : (0 : Fin 3) ≠ 1)) t0 t1
  exact not_baseBetaTiled_paper (Erdos634.Draft.ScaleBaseBetaFull.scaleBaseBeta N D hN h4 h3' α β a b c r hα h3 hd hr hb ⟨τ, t0, t1, t2⟩)

/-- the same `Leaves`, with the iso-beta leaf closed by the paper route (Theorem 37 = `thm37_j1`) -/
theorem leaves_of_rem_paper (R : RemLeaves) : Leaves :=
  ⟨fun N D hs => reptile_leaf N D hs, R.iso2, R.iso3, R.iso4, leaf_iso5, leaf_iso6_paper, leaf_iso7, leaf_g1a, leaf_g1b,
    R.g2a, R.g2b, R.g2c, R.g2d⟩

end Erdos634.Draft.BRPFG

#print axioms Erdos634.Draft.BRPFG.not_baseBetaTiled_paper
#print axioms Erdos634.Draft.BRPFG.leaf_iso6_paper
#print axioms Erdos634.Draft.BRPFG.leaves_of_rem
#print axioms Erdos634.Draft.BRPFG.prime_tilings_paper_chain_g
