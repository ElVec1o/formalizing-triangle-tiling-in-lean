import Mathlib
import Erdos634.Draft.BRPFG

/-!
# BRPFOwn3: own-route leaves iso5, iso7, g1a (the printed Theorem 42 case tree for the tile `(alpha, beta, 2 alpha + beta)`), each from its OWN branch of `BRPFG.excl32`  (NOTE/UNAUDITED)

Credit: Michael Beeson and Rosu (arXiv 2607.23453 v3, Theorem 42, Table 1 of Beeson [3]), Beeson (1206.2229v4), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.  Formalization debt, not progress on the /goal outcomes.
`BRPFG.excl32` proves all five shapes in one theorem, so every leaf built from it reaches `RWStatementProof.rwStatement` (through its branch for the shape `(2 alpha, beta, alpha + beta)`, which `BRPFMain1.leaf_g1b_own` replaces by Theorem 41).
Here each leaf uses only its own branch:
* `leaf_iso5_own` : `(alpha, alpha, alpha + 2 beta)` by `Row11.prime_excluded_any_label`;
* `leaf_iso7_own` : `(alpha + beta, alpha + beta, alpha)` by `Row13.rational_any_label`, `RAStatementProof.raStatement` and `BRPFG.not_baseBetaTiled_paper` (Theorem 37 via `thm37_j1`, NOT the project's `not_baseBetaTiled = basebeta_full_unc`);
* `leaf_g1a_own` : `(alpha, 2 alpha, 2 beta)` by `Row15.rational_any_label` and `rMinus4`.
The scan (`BRPFOwnDeps`, `machinery/BRPF_OWN_ROUTE_SCAN.txt`) shows that none reaches `theoremP_6`, `rwStatement`, `basebeta_full_unc`.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.TilePlacement Erdos634.Draft.TheoremPConditional Erdos634.Draft.LaczFormal Erdos634.BaseBetaTargetCoord
  Erdos634.Draft.BRPFF Erdos634.Draft.BRPFG

namespace Erdos634.Draft.BRPFOwn3

theorem leaf_iso5_own (N : ℕ) (D : CongruentDissection N) (α β : ℝ) (hα : IrrPi α) (h3 : 3 * α + 2 * β = Real.pi)
    (ht : TileAngles D α β (2 * α + β)) (hg : TgtAngles D α α (α + 2 * β)) : Excl N := by
  intro hN h4 h3'
  obtain ⟨a, b, c, hd⟩ := tile_threeAlpha ht
  obtain ⟨τ, t0, t1, t2⟩ := hg
  exact Row11.prime_excluded_any_label D hα h3 hd
    (τ.injective.ne (by decide : (0 : Fin 3) ≠ 1)) t0 t1 hN

theorem leaf_iso7_own (N : ℕ) (D : CongruentDissection N) (α β : ℝ) (hα : IrrPi α) (h3 : 3 * α + 2 * β = Real.pi)
    (ht : TileAngles D α β (2 * α + β)) (hg : TgtAngles D (α + β) (α + β) α) : Excl N := by
  intro hN h4 h3'
  obtain ⟨a, b, c, hd⟩ := tile_threeAlpha ht
  obtain ⟨τ, t0, t1, t2⟩ := hg
  obtain ⟨r, hr, hb⟩ := Row13.rational_any_label D hα h3 hd
    (τ.injective.ne (by decide : (0 : Fin 3) ≠ 1)) t0 t1
  exact not_baseBetaTiled_paper (Erdos634.Draft.RAStatementProof.raStatement N D hN h4 h3' α β a b c r hα h3 hd hr hb ⟨τ, t0, t1, t2⟩)

theorem leaf_g1a_own (N : ℕ) (D : CongruentDissection N) (α β : ℝ) (hα : IrrPi α) (h3 : 3 * α + 2 * β = Real.pi)
    (ht : TileAngles D α β (2 * α + β)) (hg : TgtAngles D α (2 * α) (2 * β)) : Excl N := by
  intro hN h4 h3'
  obtain ⟨a, b, c, hd⟩ := tile_threeAlpha ht
  obtain ⟨σ, m0, o0, m1, o1, m2, o2⟩ := id hd
  have s01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have s20 : σ 2 ≠ σ 0 := σ.injective.ne (by decide)
  have s21 : σ 2 ≠ σ 1 := σ.injective.ne (by decide)
  obtain ⟨τ, t0, t1, t2⟩ := tgt_swap hg
  obtain ⟨r, hr, -⟩ := Row15.rational_any_label D α β hα h3 s01 s20 s21 m0 m1
    (τ.injective.ne (by decide : (0 : Fin 3) ≠ 1)) t0 t1
  rw [o0, o2] at hr
  exact Erdos634.Geometry.rMinus4 N D hN h4 h3' α β a b c r hα h3 hd hr
    (Rows11_13AnyLabel.b_of_rational h3 hd hr) ⟨τ, t0, t1, t2⟩

end Erdos634.Draft.BRPFOwn3

#print axioms Erdos634.Draft.BRPFOwn3.leaf_iso5_own
#print axioms Erdos634.Draft.BRPFOwn3.leaf_iso7_own
#print axioms Erdos634.Draft.BRPFOwn3.leaf_g1a_own
