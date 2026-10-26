import Mathlib
import Erdos634.Draft.BeesonOther633I
import Erdos634.Draft.BeesonMap27c
import Erdos634.BADFinal

/-!
# B633N batch A: Erdos 633 (Beeson-Laczkovich-Zhang, arXiv 2604.03609 v3), Theorem 1 left to right with NO cited hypothesis left

NOTE, UNAUDITED.  Credit: Michael Beeson, Miklos Laczkovich, Yan X. Zhang (statements and printed proofs of 2604.03609), Michael Beeson (arXiv 1206.2229v4,
Theorem 4: `m^2 + N = 2k^2`; its Lean form is `BeesonMap27c.t10_dis`, derived from a REAL `CongruentDissection` through Beeson's coloring theorem),
Laczkovich (1995 Thm 4.1 / 5.3), Snover-Waiveris-Williams (1991), Roșu, Paliy, Herdt.  Formalization debt, not progress on the /goal outcomes.

The earlier file `BeesonOther633I` proved `thm1_forward_cong` from ONE remaining cited hypothesis, `Thm4Hyp D` (Beeson's Theorem 4 for the dissection `D`).  The project
already has Beeson's Theorem 4 for real dissections (`BeesonMap27c.t10_dis`); this file connects the two:

* `no_triple3`: the tile shape `(alpha, beta, 2 alpha + beta)` is never similar (as an angle triple) to `(2 alpha, beta, alpha + beta)` when `alpha, beta > 0`
  (the hypothesis `hns` of `t10_dis`, derived here, not assumed).
* `thm4hyp`: `Thm4Hyp D` holds for EVERY `CongruentDissection N` (no hypothesis).  Vertex relabelling of model and target by `perm_equiv`, `relabelCD`.
* `thm1_forward_unc`: **Theorem 1, left to right, for every congruent dissection of `T` into a non-square number `N` of tiles**: `ThmOneRHS D.target`, with
  NO hypothesis other than `N` not a square.  The cited Thms 5, 6, 8 are Lean theorems (`thm5_bridge`, `thm6_bridge`, `comm_of_zhang`), Thm 11 is Laczkovich 1995 Thm 4.1
  (`LaczFormal4.thm41_sim`), Beeson's Thm 4 is `t10_dis`.  Non-vacuity: `thm1_143_unc` (the real 143 tiling, `N = 143`); for the non-vacuous route through Beeson's Thm 4 see the 28/63-tilings in `BeesonOther633H.clause7_ctl*`.
-/

open Real Erdos634.Geometry Erdos634.Draft.LaczFormal
open Erdos634.Draft.BeesonOther633A Erdos634.Draft.BeesonOther633G Erdos634.Draft.BeesonOther633H Erdos634.Draft.BeesonOther633I

namespace Erdos634.Draft.B633NA

variable {N : ℕ}

/-- The tile shape and the target shape of Beeson's Theorem 4 are never similar for positive `alpha, beta`. -/
theorem no_triple3 {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ¬ Erdos634.BeesonColoring.Triple3 (2 * α) β (α + β) α β (2 * α + β) := by
  unfold Erdos634.BeesonColoring.Triple3
  rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;> linarith

/-- **Beeson 1206.2229 Thm 4 for the dissection `D`, with no hypothesis.** -/
theorem thm4hyp (D : CongruentDissection N) : Thm4Hyp D := by
  intro α β hrel hmod htar
  have mem : ∀ x ∈ [α, β, π - α - β], 0 < x := by
    intro x hx
    have := hmod.subset hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h | h <;> rw [h] <;> exact Erdos634.MarchFlank.cornerAngle_pos D.model _
  have hα : 0 < α := mem α (by simp)
  have hβ : 0 < β := mem β (by simp)
  -- the model, in the order (alpha, beta, 2 alpha + beta)
  obtain ⟨σ, hσ⟩ := perm_equiv (a := ![α, β, π - α - β]) (b := D.model.angleAt) (by simpa using hmod)
  have hd : D.model.ThreeAlphaData α β (D.model.oppLen (σ 0)) (D.model.oppLen (σ 1)) (D.model.oppLen (σ 2)) :=
    ⟨σ, (hσ 0).symm, rfl, (hσ 1).symm, rfl, by have := (hσ 2).symm; simp at this; linarith, rfl⟩
  -- the target, in the order (2 alpha, beta, alpha + beta)
  obtain ⟨τ, hτ⟩ := perm_equiv (a := D.target.angleAt) (b := ![2 * α, β, α + β]) (by simpa using htar)
  have key : ∀ k, (Erdos634.BADL2.relabelCD D τ.symm).target.angleAt k = (![2 * α, β, α + β] : Fin 3 → ℝ) k := by
    intro k
    have h1 : (Erdos634.BADL2.relabelCD D τ.symm).target.angleAt k = D.target.angleAt (τ.symm k) :=
      Erdos634.BADL2.relabel_ang D.target τ.symm k
    rw [h1, hτ (τ.symm k)]; simp
  obtain ⟨-, M, K, hM, -, -, hMK, hK, hsin, -⟩ :=
    Erdos634.Draft.BeesonMap27c.t10_dis (Erdos634.BADL2.relabelCD D τ.symm) hrel hd
      (by simpa using key 0) (by simpa using key 1) (by simpa using key 2) (no_triple3 hα hβ)
  refine ⟨(M : ℤ), (K : ℤ), by exact_mod_cast hK.ne', by simpa using hsin, ?_⟩
  exact_mod_cast (by omega : N + M ^ 2 = 2 * K ^ 2)

/-- **Theorem 1, left to right, unconditionally**: a congruent dissection of `T` into a non-square number of tiles forces one of conditions (1)-(8). -/
theorem thm1_forward_unc (D : CongruentDissection N) (hN : ¬ IsSquare N) : ThmOneRHS D.target :=
  thm1_forward_cong D hN (thm4hyp D)

theorem thm1_143_unc : ∃ D : CongruentDissection 143, ThmOneRHS D.target := thm1_143

#print axioms no_triple3
#print axioms thm4hyp
#print axioms thm1_forward_unc

end Erdos634.Draft.B633NA
