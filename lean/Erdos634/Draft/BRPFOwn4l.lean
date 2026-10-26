import Mathlib
import Erdos634.Draft.BRPFOwn4k

/-!
# BRPFOwn4l: the printed Theorem 37 from printedL34 (Lemmas 32-34), conditional on the apex fan  (NOTE/UNAUDITED)
Credit: Michael Beeson and Rosu (arXiv 2607.23453 v3, Lemmas 23, 30(D), 34, Theorem 37), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
`thm37_corner`: `False`, from printed Lemma 34 on the base and on the leg `p2 p0` (end hypotheses vacuous at the base corners, the apex hypothesis `L34EndW` given), Lemma 30(D),
`leg_p1_zero` and the corner tile.  `thm37_printed_cond`: with `ApexFanStmt` as a hypothesis.  Neither uses `theoremP_6`, `rwStatement`, `basebeta_full_unc`, `not_baseBetaTiled`, `thm37_j1`.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.BaseBetaTargetCoord Erdos634.Draft.SideRun

namespace Erdos634.Draft.BRPFW4

variable {N : ℕ}

theorem norm_sidedir {P Q : Plane} (h : P ≠ Q) : ‖(1 / dist P Q) • (Q - P)‖ = 1 := by
  have hd : 0 < dist P Q := dist_pos.2 h
  rw [norm_smul, ← dist_eq_norm, dist_comm Q P, Real.norm_of_nonneg (by positivity)]
  field_simp

/-- Corner step of the printed Theorem 37: `False` from printed Lemma 34 on the base and a leg.  Hypotheses unsatisfiable by Theorem 37 itself (this is the proof-by-contradiction step; the conclusion is `False`/the hypotheses describe the tiling Theorem 37 excludes). Sanity: `BRPFW4S7Pos.endW44` shows the apex end hypothesis fires on the real 44-tiling (j = 2). -/
theorem thm37_corner (k m : ℕ) (hm : 1 ≤ m) (hmk : m < k) (hco : Nat.Coprime m k) (D₀ : CongruentDissection N)
    (hMod : Erdos634.Draft.FDBBaseBetaE1.HasSides D₀.model ((m : ℝ) * k) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((k : ℝ) ^ 2))
    (hnoγ : ∀ t (i : Fin 3), (D₀.tile t).pts i ∈ Set.range D₀.target.pts → (D₀.tile t).localAngle ((D₀.tile t).pts i) ≠ gammaT m k)
    {p0 p1 p2 : Fin 3} (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h12 : p1 ≠ p2)
    (hnoA0 : ∀ i, (D₀.tile i).localAngle (D₀.target.pts p0) ≠ alphaT m k)
    (hnoA1 : ∀ i, (D₀.tile i).localAngle (D₀.target.pts p1) ≠ alphaT m k)
    (hB0 : D₀.target.angleAt p0 = betaT m k)
    (hbase : dist (D₀.target.pts p0) (D₀.target.pts p1) = (m : ℝ) * (3 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2))
    (hleg : dist (D₀.target.pts p2) (D₀.target.pts p0) = (k : ℝ) ^ 3)
    (hEnd : L34EndW D₀ k m (D₀.target.pts p2)
      ((1 / dist (D₀.target.pts p2) (D₀.target.pts p0)) • (D₀.target.pts p0 - D₀.target.pts p2))) : False := by
  have vac0 : ∀ d : Plane, L34EndW D₀ k m (D₀.target.pts p0) d := by
    intro d i₀ E W hV hd hE hα
    exact absurd hα (hnoA0 i₀)
  have vac1 : ∀ d : Plane, L34EndW D₀ k m (D₀.target.pts p1) d := by
    intro d i₀ E W hV hd hE hα
    exact absurd hα (hnoA1 i₀)
  obtain ⟨x1, y1, z1, hs1, hz1, SE1, -⟩ := side_counts_printed k m hm hmk hco D₀ hMod hnoγ h01 h02 h12 (vac0 _) (vac1 _)
  obtain ⟨x2, y2, z2, hs2, hz2, SE2, -⟩ := side_counts_printed k m hm hmk hco D₀ hMod hnoγ h02 h01 h12.symm (vac0 _) hEnd
  rw [hbase] at hs1
  rw [dist_comm, hleg] at hs2
  have hx1 := x_zero_base k m hm hmk hco x1 y1 z1 hs1 hz1
  have hx2 := x_zero_leg k m hm hmk x2 y2 z2 hs2 hz2
  subst hx1
  subst hx2
  have hcr : cross ((1 / dist (D₀.target.pts p0) (D₀.target.pts p1)) • (D₀.target.pts p1 - D₀.target.pts p0))
      ((1 / dist (D₀.target.pts p0) (D₀.target.pts p2)) • (D₀.target.pts p2 - D₀.target.pts p0)) ≠ 0 := by
    have hc := Erdos634.Draft.BRPFCInst.tile_cross_ne D₀.target h01 h02 h12
    have hd1 : 0 < dist (D₀.target.pts p0) (D₀.target.pts p1) := dist_pos.2 (fun h => h01 (D₀.target.indep.injective h))
    have hd2 : 0 < dist (D₀.target.pts p0) (D₀.target.pts p2) := dist_pos.2 (fun h => h02 (D₀.target.indep.injective h))
    have : cross ((1 / dist (D₀.target.pts p0) (D₀.target.pts p1)) • (D₀.target.pts p1 - D₀.target.pts p0))
        ((1 / dist (D₀.target.pts p0) (D₀.target.pts p2)) • (D₀.target.pts p2 - D₀.target.pts p0)) =
        (1 / dist (D₀.target.pts p0) (D₀.target.pts p1)) * (1 / dist (D₀.target.pts p0) (D₀.target.pts p2)) *
          cross (D₀.target.pts p1 - D₀.target.pts p0) (D₀.target.pts p2 - D₀.target.pts p0) := by
      simp [cross]; ring
    rw [this]
    exact mul_ne_zero (by positivity) hc
  exact corner_contra D₀ k m hm hmk hMod (norm_sidedir (fun h => h01 (D₀.target.indep.injective h)))
    (norm_sidedir (fun h => h02 (D₀.target.indep.injective h))) hcr ⟨p0, rfl⟩ hnoA0 hnoγ
    (unique_beta_tile D₀ m k hm hmk hMod hB0 hnoA0) SE1 SE2

/-- **Theorem 37 (printed route), conditional on the apex fan.**  There is no dissection of the isosceles-beta triangle `(k^3, k^3, m (3k^2 - m^2))` into tiles `(km, k^2 - m^2, k^2)`
(`1 <= m < k`, `gcd = 1`), if the apex fan holds.  Hypotheses unsatisfiable by Theorem 37 itself (this is the proof-by-contradiction step; the conclusion is `False`/the hypotheses describe the tiling Theorem 37 excludes). Sanity: `BRPFW4S7Pos.endW44` shows the apex end hypothesis fires on the real 44-tiling (j = 2). -/
theorem thm37_printed_cond (hFan : ApexFanStmt) (k m : ℕ) (hm : 1 ≤ m) (hmk : m < k) (hco : Nat.Coprime m k)
    (D₀ : CongruentDissection N)
    (hT : Erdos634.Draft.FDBBaseBetaE1.HasSides D₀.target ((k : ℝ) ^ 3) ((k : ℝ) ^ 3) ((m : ℝ) * (3 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2)))
    (hMod : Erdos634.Draft.FDBBaseBetaE1.HasSides D₀.model ((m : ℝ) * k) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((k : ℝ) ^ 2)) : False := by
  obtain ⟨hng, τ, B0, B1, B2, hnoA0, hnoA1, d1, d2, d3⟩ := iso_vertex_facts D₀ m k hm hmk hMod hT
  have n01 : τ 0 ≠ τ 1 := τ.injective.ne (by decide)
  have n02 : τ 0 ≠ τ 2 := τ.injective.ne (by decide)
  have n12 : τ 1 ≠ τ 2 := τ.injective.ne (by decide)
  rcases hFan N D₀ k m hm hmk hco hMod τ d1 d2 d3 with h | h
  · refine thm37_corner k m hm hmk hco D₀ hMod hng n01 n02 n12 hnoA0 hnoA1 B0 d3 d2 ?_
    rw [d2]; exact h
  · have d1' : dist (D₀.target.pts (τ 2)) (D₀.target.pts (τ 1)) = (k : ℝ) ^ 3 := by rw [dist_comm]; exact d1
    refine thm37_corner k m hm hmk hco D₀ hMod hng n01.symm n12 n02 hnoA1 hnoA0 B1 (by rw [dist_comm]; exact d3) d1' ?_
    rw [d1']; exact h

/-- Variant of `thm37_printed_cond` with an explicit vertex labelling `tau`.  Hypotheses unsatisfiable by Theorem 37 itself (this is the proof-by-contradiction step; the conclusion is `False`/the hypotheses describe the tiling Theorem 37 excludes). Sanity: `BRPFW4S7Pos.endW44` shows the apex end hypothesis fires on the real 44-tiling (j = 2). -/
theorem thm37_printed_cond' (hFan : ApexFanStmt) (k m : ℕ) (hm : 1 ≤ m) (hmk : m < k) (hco : Nat.Coprime m k)
    (D₀ : CongruentDissection N) (τ : Equiv.Perm (Fin 3))
    (h1 : dist (D₀.target.pts (τ 1)) (D₀.target.pts (τ 2)) = (k : ℝ) ^ 3)
    (h2 : dist (D₀.target.pts (τ 2)) (D₀.target.pts (τ 0)) = (k : ℝ) ^ 3)
    (h3 : dist (D₀.target.pts (τ 0)) (D₀.target.pts (τ 1)) = (m : ℝ) * (3 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2))
    (hMod : Erdos634.Draft.FDBBaseBetaE1.HasSides D₀.model ((m : ℝ) * k) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((k : ℝ) ^ 2)) : False :=
  thm37_printed_cond hFan k m hm hmk hco D₀ ⟨τ, h1, h2, h3⟩ hMod

end Erdos634.Draft.BRPFW4

#print axioms Erdos634.Draft.BRPFW4.thm37_printed_cond
