import Erdos634.Draft.L95CFig3Br2
import Erdos634.Draft.L95CFig3gBr2

/-!
# L95C Fig3Bridge: the printed Theorem 2.3 from the pictures of Fig. 3 (Stage C4/C6 bridge, 2026-10-26)

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) 79-94, Thm 2.3, Fig. 3), Beeson (arXiv 1206.2229), Beeson-Zhang, Zhang, Roșu, Paliy, Herdt, Mihaletzky.
For a rational tile `R` with `b = 2 k a`, `c = (4 k^2 - 1) a`, `1/2 < k < 1` (`k = cos alpha`), the picture of Fig. 3 for `alpha < pi/4` (`2 k^2 > 1`, `L95CFig3Br2`) or for
`pi/4 < alpha < pi/3` (`2 k^2 < 1`, `L95CFig3gBr2`) gives the conclusion of `Laczkovich9t.thm23_first`; `2 k^2 = 1` is impossible for rational `k` (`alpha = pi/4` never occurs).
`fig3_bridge` is the printed Theorem 2.3 (for the explicit target `T`), `fig3_any` for every triangle `T'` with angles `(alpha, alpha, pi - 2 alpha)`.
-/

namespace Erdos634.L95C.Fig3B

open Erdos634.Geometry Erdos634.CertCoord Erdos634.LaczL22 Erdos634.LaczL21 Erdos634.Realizable Erdos634.LaczTransport EuclideanGeometry

/-- The conclusion of `Laczkovich9t.thm23_first`, as a proposition. -/
def Thm23First (R : RTri) : Prop :=
  ∃ (T : Tri) (q : ℕ) (hq : 0 < q) (M : ℕ)
    (C : Erdos634.RegionDissection.CongruentRegionDissection M),
    C.region = T.carrier ∧
    C.model = scaleTri (1 / (q : ℝ)) (one_div_pos.mpr (Nat.cast_pos.mpr hq)).ne' R.Δ ∧
    cornerAngle (T.pts 1) (T.pts 0) (T.pts 2) = cornerAngle (R.Δ.pts 1) (R.Δ.pts 0) (R.Δ.pts 2) ∧
    cornerAngle (T.pts 2) (T.pts 1) (T.pts 0) = cornerAngle (R.Δ.pts 1) (R.Δ.pts 0) (R.Δ.pts 2)

theorem fig3_bridge_lt (R : RTri) (k : ℚ) (hk : (1 : ℚ) / 2 < k) (hk2 : k < 1)
    (hB : R.b = 2 * k * R.a) (hC : R.c = (4 * k ^ 2 - 1) * R.a) (hreg : 1 < 2 * k ^ 2) : Thm23First R := by
  let X : Erdos634.L95C.F3.Ctx := ⟨R, k, hk, hk2, hB, hC, hreg⟩
  obtain ⟨q, hq, M, C, hC1, hC2⟩ := RatSimDiss.toCongruent R.rational X.T0_ratsim
  exact ⟨X.T0, q, hq, M, C, hC1, hC2, X.T0_angle0, X.T0_angle1⟩

theorem fig3_bridge_gt (R : RTri) (k : ℚ) (hk : (1 : ℚ) / 2 < k) (hk2 : k < 1)
    (hB : R.b = 2 * k * R.a) (hC : R.c = (4 * k ^ 2 - 1) * R.a) (hreg : 2 * k ^ 2 < 1) : Thm23First R := by
  let X : Erdos634.L95C.F3g.Ctx := ⟨R, k, hk, hk2, hB, hC, hreg⟩
  obtain ⟨q, hq, M, C, hC1, hC2⟩ := RatSimDiss.toCongruent R.rational X.T0_ratsim
  exact ⟨X.T0, q, hq, M, C, hC1, hC2, X.T0_angle0, X.T0_angle1⟩

theorem two_k_sq_ne (k : ℚ) : 2 * k ^ 2 ≠ 1 := by
  intro h
  have h2 : ((2 * k : ℚ) : ℝ) ^ 2 = 2 := by
    have : (2 * k ^ 2 : ℚ) = 1 := h
    have h' : ((2 * k ^ 2 : ℚ) : ℝ) = 1 := by exact_mod_cast this
    push_cast at h' ⊢
    nlinarith
  have h3 : Real.sqrt 2 = |((2 * k : ℚ) : ℝ)| := by
    rw [← h2, Real.sqrt_sq_eq_abs]
  apply irrational_sqrt_two
  refine ⟨|2 * k|, ?_⟩
  rw [h3]; push_cast; rfl

/-- **Laczkovich Theorem 2.3, first part, from the pictures of Fig. 3** (`k = cos alpha` rational in `(1/2, 1)`): same statement and hypotheses as `Laczkovich9t.thm23_first`. -/
theorem fig3_bridge (R : RTri) (k : ℚ) (hk : (1 : ℚ) / 2 < k) (hk2 : k < 1)
    (hB : R.b = 2 * k * R.a) (hC : R.c = (4 * k ^ 2 - 1) * R.a) : Thm23First R := by
  rcases lt_trichotomy (2 * k ^ 2) 1 with h | h | h
  · exact fig3_bridge_gt R k hk hk2 hB hC h
  · exact absurd h (two_k_sq_ne k)
  · exact fig3_bridge_lt R k hk hk2 hB hC h

theorem fig3_agrees (R : RTri) (k : ℚ) (hk : (1 : ℚ) / 2 < k) (hk2 : k < 1)
    (hB : R.b = 2 * k * R.a) (hC : R.c = (4 * k ^ 2 - 1) * R.a) : Thm23First R :=
  Erdos634.Laczkovich9t.thm23_first R k hk hk2 hB hC

/-- Theorem 2.3 for every triangle with angle `alpha` at `T'_0` and at `T'_1`, from the pictures (cf. `Laczkovich9u.thm23_any`). -/
theorem fig3_any (R : RTri) (k : ℚ) (hk : (1 : ℚ) / 2 < k) (hk2 : k < 1)
    (hB : R.b = 2 * k * R.a) (hC : R.c = (4 * k ^ 2 - 1) * R.a) (T' : Tri)
    (h0 : cornerAngle (T'.pts 1) (T'.pts 0) (T'.pts 2) = cornerAngle (R.Δ.pts 1) (R.Δ.pts 0) (R.Δ.pts 2))
    (h1 : cornerAngle (T'.pts 2) (T'.pts 1) (T'.pts 0) = cornerAngle (R.Δ.pts 1) (R.Δ.pts 0) (R.Δ.pts 2)) :
    ∃ (s : ℝ) (hs : 0 < s) (M : ℕ) (D' : CongruentDissection M),
      D'.target.carrier = T'.carrier ∧ D'.model.Congruent (scaleTri s hs.ne' R.Δ) := by
  obtain ⟨T, q, hq, M, C, hC1, hC2, hang0, hang1⟩ := fig3_bridge R k hk hk2 hB hC
  obtain ⟨s, hs, D', e1, e2⟩ := transport_region R.Δ T q hq M C hC1 hC2 T' 2 0 1 (by decide) (by decide)
    (by decide)
    (by rw [angle_comm (T.pts 2) (T.pts 0) (T.pts 1), angle_comm (T'.pts 2) (T'.pts 0) (T'.pts 1)]
        exact hang0.trans h0.symm)
    (by rw [angle_comm (T.pts 0) (T.pts 1) (T.pts 2), angle_comm (T'.pts 0) (T'.pts 1) (T'.pts 2)]
        exact hang1.trans h1.symm)
  exact ⟨s, hs, M, D', e1, e2⟩

end Erdos634.L95C.Fig3B
#print axioms Erdos634.L95C.Fig3B.fig3_bridge
#print axioms Erdos634.L95C.Fig3B.fig3_any
