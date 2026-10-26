import Mathlib
import Erdos634.Draft.BRPFOwn4l
import Erdos634.Draft.BRPFOwnExcl

/-!
# BRPFOwn4m: the printed-route Theorem 37 wired into the own-route case tree  (NOTE/UNAUDITED)
Credit: Michael Beeson and Rosu (arXiv 2607.23453 v3, Lemmas 23-36, Theorems 37, 42), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
`not_baseBetaTiled_printed`, `leaf_iso6_printed`, `own_leaves_printed`, `own_exclusion_printed`, `prime_tilings_own_route_printed`: the own route with the iso-beta leaf closed by
`thm37_printed_cond` (printed Lemmas 32-34 via `printedL34`, Lemma 30(D), corner tile), conditional ONLY on `ApexFanStmt`.  `BeesonMap31c.thm37_j1` is not used for that leaf.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.TilePlacement Erdos634.Draft.TheoremPConditional Erdos634.Draft.LaczFormal Erdos634.BaseBetaTargetCoord
  Erdos634.Draft.BRPFG Erdos634.Draft.BRPFF Erdos634.Draft.W1L1 Erdos634.Draft.W1L2 Erdos634.Draft.W1L3

namespace Erdos634.Draft.BRPFOwn4m

theorem not_baseBetaTiled_printed (hFan : Erdos634.Draft.BRPFW4.ApexFanStmt) : ¬ BaseBetaTiled := by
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
  refine Erdos634.Draft.BRPFW4.thm37_printed_cond' hFan f e he hef hco D' σ.symm ?_ ?_ ?_ ?_
  · rw [hd, hs, hs]; exact e12
  · rw [hd, hs, hs, dist_comm]; exact e02
  · rw [hd, hs, hs]; exact e01
  · refine ⟨1, ?_, ?_, ?_⟩
    · simpa [sideOpp] using h0
    · simpa [sideOpp] using h1
    · simpa [sideOpp] using h2

theorem leaf_iso6_printed (hFan : Erdos634.Draft.BRPFW4.ApexFanStmt) (N : ℕ) (D : CongruentDissection N) (α β : ℝ) (hα : IrrPi α)
    (h3 : 3 * α + 2 * β = Real.pi) (ht : TileAngles D α β (2 * α + β)) (hg : TgtAngles D β β (3 * α)) : Excl N := by
  intro hN h4 h3'
  obtain ⟨a, b, c, hd⟩ := tile_threeAlpha ht
  obtain ⟨τ, t0, t1, t2⟩ := hg
  obtain ⟨r, hr, hb⟩ := Row12.rational_any_label D hα h3 hd (τ.injective.ne (by decide : (0 : Fin 3) ≠ 1)) t0 t1
  exact not_baseBetaTiled_printed hFan (Erdos634.Draft.ScaleBaseBetaFull.scaleBaseBeta N D hN h4 h3' α β a b c r hα h3 hd hr hb ⟨τ, t0, t1, t2⟩)

theorem own_leaves_printed (hFan : Erdos634.Draft.BRPFW4.ApexFanStmt) : Leaves :=
  ⟨fun N D hs => reptile_leaf N D hs,
   Erdos634.Draft.BRPFH.rem_leaves.iso2, Erdos634.Draft.BRPFH.rem_leaves.iso3, Erdos634.Draft.BRPFH.rem_leaves.iso4,
   Erdos634.Draft.BRPFOwn3.leaf_iso5_own, leaf_iso6_printed hFan, Erdos634.Draft.BRPFOwn3.leaf_iso7_own,
   Erdos634.Draft.BRPFOwn3.leaf_g1a_own, Erdos634.Draft.BRPFMain1.leaf_g1b_own,
   Erdos634.Draft.BRPFH.rem_leaves.g2a, Erdos634.Draft.BRPFH.rem_leaves.g2b, Erdos634.Draft.BRPFH.rem_leaves.g2c,
   Erdos634.Draft.BRPFH.rem_leaves.g2d⟩

theorem own_chain_printed (hFan : Erdos634.Draft.BRPFW4.ApexFanStmt) (N : ℕ) (D : CongruentDissection N) : Excl N :=
  prime_tilings_paper_chain (citedThm3_of_w1 w1_thm3) (citedThm4_of_w1 w1_thm4) (citedThm7c_of_w1 w1_thm7c)
    (citedThm9_of_w1 w1_thm9) (own_leaves_printed hFan) N D

theorem own_exclusion_printed (hFan : Erdos634.Draft.BRPFW4.ApexFanStmt) : Erdos634.Draft.BRPFOwnMain.OwnExclusion :=
  fun N D hp h4 h3 => own_chain_printed hFan N D hp h4 h3

/-- **The prime case by the printed route, conditional only on the apex fan (`ApexFanStmt`, the build)**: a prime `N` is a tile count iff `N = 2`, `N = 3` or `N = 1 (mod 4)`. -/
theorem prime_tilings_own_route_printed (hFan : Erdos634.Draft.BRPFW4.ApexFanStmt) {N : ℕ} (hN : N.Prime) :
    Nonempty (CongruentDissection N) ↔ (N = 2 ∨ N = 3 ∨ N % 4 = 1) :=
  Erdos634.Draft.BRPFOwnMain.prime_tilings_own_route_of (own_exclusion_printed hFan) hN

end Erdos634.Draft.BRPFOwn4m

#print axioms Erdos634.Draft.BRPFOwn4m.prime_tilings_own_route_printed
