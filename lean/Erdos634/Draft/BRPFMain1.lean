import Mathlib
import Erdos634.Draft.BRPFG
import Erdos634.Draft.BRPFA
import Erdos634.BADFinal
import Erdos634.MarchFlank

/-!
# BRPF Main 1: own-route leaves iso6 and g1b (no theoremP_6 / rwStatement / basebeta_full_unc)

NOTE, UNAUDITED.  Credit: Michael Beeson and Rosu (arXiv 2607.23453 v3, Thms 37 and 41), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
Formalization debt, not progress on the /goal outcomes.

* `leaf_iso6_own` : `BRPFG.leaf_iso6_paper` (Theorem 37 via `BeesonMap31c.thm37_j1`); dependency scan: theoremP_6 not reachable.
* `leaf_g1b_own`  : the triquadratic shape `(2 alpha, beta, alpha + beta)` from `BRPFA.r_t41_v3` (Theorem 41): `N` not squarefree, so not prime.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.TilePlacement Erdos634.Draft.TheoremPConditional Erdos634.Draft.BRPFG Erdos634.Draft.BRPFF Erdos634.Draft.LaczFormal

namespace Erdos634.Draft.BRPFMain1

theorem leaf_iso6_own (N : ℕ) (D : CongruentDissection N) (α β : ℝ) (hα : IrrPi α) (h3 : 3 * α + 2 * β = Real.pi)
    (ht : TileAngles D α β (2 * α + β)) (hg : TgtAngles D β β (3 * α)) : Excl N :=
  leaf_iso6_paper N D α β hα h3 ht hg

theorem leaf_g1b_own (N : ℕ) (D : CongruentDissection N) (α β : ℝ) (hα : IrrPi α) (h3 : 3 * α + 2 * β = Real.pi)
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
  obtain ⟨j, m, k, hj, -, hns⟩ := Erdos634.Draft.BRPFA.r_t41_v3 D' hα0 hβ0 hirr h3 (by rw [hM]; exact hd)
    (by rw [hA]; exact t0) (by rw [hA]; exact t1) (by rw [hA]; exact t2)
  exact hns hN.squarefree

end Erdos634.Draft.BRPFMain1

#print axioms Erdos634.Draft.BRPFMain1.leaf_iso6_own
#print axioms Erdos634.Draft.BRPFMain1.leaf_g1b_own
