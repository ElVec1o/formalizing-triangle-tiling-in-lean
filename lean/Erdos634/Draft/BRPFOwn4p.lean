import Mathlib
import Erdos634.Draft.BRPFOwn4o
import Erdos634.Draft.BRPFOwnExcl
import Erdos634.Draft.BRPFMain1

/-!
# BRPFOwn4p: the prime case, printed route throughout the Theorem 37 / 41 leaves  (NOTE/UNAUDITED)
Credit: Michael Beeson and Rosu (arXiv 2607.23453 v3, Lemmas 23-36, Theorems 37, 41, 42), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
`leaf_iso7_printed` (Theorem R-A, then `not_baseBetaTiled_printed`), `leaf_g1b_printed` (`r_t41_v3_printed`), `leaf_iso6_printed`; `prime_tilings_own_route_printed2`.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.TilePlacement Erdos634.Draft.TheoremPConditional Erdos634.Draft.BRPFG Erdos634.Draft.BRPFF Erdos634.Draft.LaczFormal
  Erdos634.BaseBetaTargetCoord Erdos634.Draft.W1L1 Erdos634.Draft.W1L2 Erdos634.Draft.W1L3

namespace Erdos634.Draft.BRPFOwn4p

theorem leaf_iso7_printed (N : ℕ) (D : CongruentDissection N) (α β : ℝ) (hα : IrrPi α) (h3 : 3 * α + 2 * β = Real.pi)
    (ht : TileAngles D α β (2 * α + β)) (hg : TgtAngles D (α + β) (α + β) α) : Excl N := by
  intro hN h4 h3'
  obtain ⟨a, b, c, hd⟩ := tile_threeAlpha ht
  obtain ⟨τ, t0, t1, t2⟩ := hg
  obtain ⟨r, hr, hb⟩ := Row13.rational_any_label D hα h3 hd
    (τ.injective.ne (by decide : (0 : Fin 3) ≠ 1)) t0 t1
  exact Erdos634.Draft.BRPFOwn4m.not_baseBetaTiled_printed Erdos634.Draft.BRPFW4.apex_fan
    (Erdos634.Draft.RAStatementProof.raStatement N D hN h4 h3' α β a b c r hα h3 hd hr hb ⟨τ, t0, t1, t2⟩)

/-- The `g1b` leaf via the printed Theorem 41 (`r_t41_v3_printed`).  NOTE: the conclusion `Excl N` is proved WITHOUT using `N % 4 = 3` or `3 < N` (the binders are introduced and ignored): only primality is used (the proof is a hypothesis-weaker argument than the leaf requires). -/
theorem leaf_g1b_printed (N : ℕ) (D : CongruentDissection N) (α β : ℝ) (hα : IrrPi α) (h3 : 3 * α + 2 * β = Real.pi)
    (ht : TileAngles D α β (2 * α + β)) (hg : TgtAngles D (2 * α) β (α + β)) : Excl N := by
  intro hN _ _
  obtain ⟨a, b, c, hd⟩ := tile_threeAlpha ht
  obtain ⟨τ, t0, t1, t2⟩ := hg
  obtain ⟨D', hM, -, hA⟩ : ∃ D' : CongruentDissection N, D'.model = D.model ∧
      (∀ k, D'.target.oppLen k = D.target.oppLen (τ k)) ∧
      (∀ k, D'.target.angleAt k = D.target.angleAt (τ k)) :=
    ⟨Erdos634.BADL2.relabelCD D τ, rfl, fun k => Erdos634.BADL2.relabel_opp _ _ _,
      fun k => Erdos634.BADL2.relabel_ang _ _ _⟩
  have hα0 : 0 < α := by
    obtain ⟨σ, h0, -⟩ := hd
    have := Erdos634.MarchFlank.cornerAngle_pos D.model (σ 0)
    exact lt_of_lt_of_eq this h0
  have hβ0 : 0 < β := by
    obtain ⟨σ, -, -, h1, -⟩ := hd
    have := Erdos634.MarchFlank.cornerAngle_pos D.model (σ 1)
    exact lt_of_lt_of_eq this h1
  have hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi := fun ⟨r, hr⟩ => hα ⟨r, hr⟩
  obtain ⟨j, m, k, hj, -, hns⟩ := Erdos634.Draft.BRPFOwn4o.r_t41_v3_printed D' hα0 hβ0 hirr h3 (by rw [hM]; exact hd)
    (by rw [hA]; exact t0) (by rw [hA]; exact t1) (by rw [hA]; exact t2)
  exact hns hN.squarefree

theorem own_leaves_printed2 : Leaves :=
  ⟨fun N D hs => reptile_leaf N D hs,
   Erdos634.Draft.BRPFH.rem_leaves.iso2, Erdos634.Draft.BRPFH.rem_leaves.iso3, Erdos634.Draft.BRPFH.rem_leaves.iso4,
   Erdos634.Draft.BRPFOwn3.leaf_iso5_own, Erdos634.Draft.BRPFOwn4n.leaf_iso6_printed, leaf_iso7_printed,
   Erdos634.Draft.BRPFOwn3.leaf_g1a_own, leaf_g1b_printed,
   Erdos634.Draft.BRPFH.rem_leaves.g2a, Erdos634.Draft.BRPFH.rem_leaves.g2b, Erdos634.Draft.BRPFH.rem_leaves.g2c,
   Erdos634.Draft.BRPFH.rem_leaves.g2d⟩

theorem own_exclusion_printed2 : Erdos634.Draft.BRPFOwnMain.OwnExclusion :=
  fun N D hp h4 h3 => prime_tilings_paper_chain (citedThm3_of_w1 w1_thm3) (citedThm4_of_w1 w1_thm4) (citedThm7c_of_w1 w1_thm7c)
    (citedThm9_of_w1 w1_thm9) own_leaves_printed2 N D hp h4 h3

/-- **The prime case, printed route in the Theorem 37 and Theorem 41 leaves**: a prime `N` is a tile count iff `N = 2`, `N = 3` or `N = 1 (mod 4)`. -/
theorem prime_tilings_own_route_printed2 {N : ℕ} (hN : N.Prime) :
    Nonempty (CongruentDissection N) ↔ (N = 2 ∨ N = 3 ∨ N % 4 = 1) :=
  Erdos634.Draft.BRPFOwnMain.prime_tilings_own_route_of own_exclusion_printed2 hN

end Erdos634.Draft.BRPFOwn4p

#print axioms Erdos634.Draft.BRPFOwn4p.prime_tilings_own_route_printed2
