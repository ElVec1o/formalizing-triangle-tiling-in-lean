import Erdos634.Draft.L95CFig4Br5
import Erdos634.Draft.LaczFormalTransportCor
import Erdos634.Draft.LaczFormalL24Wit

/-!
# L95C Fig4Bridge: `fig4_bridge` and `fig4_any` (Stage C2 bridge, 2026-10-26)

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) 79-94, Thm 2.4, Fig. 4), Beeson, Beeson-Zhang, Zhang, Roșu, Paliy, Herdt, Mihaletzky.
**`fig4_bridge`**: the printed Theorem 2.4, first triple, FROM THE PICTURE of Fig. 4 (the real-angle construction `L95CFig4Gen.fig4_all_angles`, scaled by `R.c/(4 s^2 c)` so that every side is a rational multiple of `R.c`,
glued from the four tiles and the trapezoid cut by the rational Lemma 2.2(ii)).  Hypotheses: a rational tile `R` with `R.a = a0 R.c`, `R.b = (1-a0^2) R.c`, `0 < a0 < 1` (equivalently `sin(alpha/2) = a0/2`
rational, `0 < alpha < pi/3`).  Conclusion: the same as `LaczL24.thm24_first` (`fig4_bridge_iff`: the two statements are the same proposition, so the picture-derived proof and the chart-derived proof of
`thm24_first` are interchangeable); `fig4_any` is the transport to every isosceles triangle with apex angle `alpha`, as `LaczTransport.thm24_first_any`.
-/

namespace Erdos634.L95C.F4

open Erdos634.Geometry Erdos634.LaczL22 Erdos634.LaczL21 Erdos634.LaczTransport Erdos634.Realizable EuclideanGeometry

/-- The conclusion of `LaczL24.thm24_first`. -/
def Thm24First (R : RTri) : Prop :=
  ∃ (T : Tri) (q : ℕ) (hq : 0 < q) (M : ℕ) (C : Erdos634.RegionDissection.CongruentRegionDissection M),
    C.region = T.carrier ∧
    C.model = scaleTri (1 / (q : ℝ)) (one_div_pos.mpr (Nat.cast_pos.mpr hq)).ne' R.Δ ∧
    dist (T.pts 1) (T.pts 0) = dist (T.pts 1) (T.pts 2) ∧
    cornerAngle (T.pts 1) (T.pts 0) (T.pts 2) = cornerAngle (R.Δ.pts 1) (R.Δ.pts 0) (R.Δ.pts 2)

theorem fig4_bridge (R : RTri) (a0 : ℚ) (ha0q : 0 < a0) (ha1q : a0 < 1)
    (hA : R.a = a0 * R.c) (hB : R.b = (1 - a0 ^ 2) * R.c) : Thm24First R := by
  let X : Ctx := ⟨R, a0, ha0q, ha1q, hA, hB⟩
  obtain ⟨q, hq, M, C, hC1, hC2⟩ := RatSimDiss.toCongruent R.rational X.T0_ratsim
  exact ⟨X.T0, q, hq, M, C, hC1, hC2, X.T0_iso, X.T0_angle⟩

/-- Agreement with the chart-derived `LaczL24.thm24_first`: literally the same proposition. -/
theorem fig4_bridge_iff (R : RTri) (a0 : ℚ) (ha0q : 0 < a0) (ha1q : a0 < 1)
    (hA : R.a = a0 * R.c) (hB : R.b = (1 - a0 ^ 2) * R.c) :
    Thm24First R ↔ ∃ (T : Tri) (q : ℕ) (hq : 0 < q) (M : ℕ)
      (C : Erdos634.RegionDissection.CongruentRegionDissection M),
      C.region = T.carrier ∧
      C.model = scaleTri (1 / (q : ℝ)) (one_div_pos.mpr (Nat.cast_pos.mpr hq)).ne' R.Δ ∧
      dist (T.pts 1) (T.pts 0) = dist (T.pts 1) (T.pts 2) ∧
      cornerAngle (T.pts 1) (T.pts 0) (T.pts 2)
        = cornerAngle (R.Δ.pts 1) (R.Δ.pts 0) (R.Δ.pts 2) := Iff.rfl

theorem fig4_agrees (R : RTri) (a0 : ℚ) (ha0q : 0 < a0) (ha1q : a0 < 1)
    (hA : R.a = a0 * R.c) (hB : R.b = (1 - a0 ^ 2) * R.c) : Thm24First R :=
  Erdos634.LaczL24.thm24_first R a0 ha0q ha1q hA hB

open Erdos634.LaczTransport Erdos634.Realizable in
/-- **The printed Theorem 2.4, first triple, from the picture, for every triangle of the shape `(α, α, π - 2α)`.** -/
theorem fig4_any (R : RTri) (a0 : ℚ) (ha0q : 0 < a0) (ha1q : a0 < 1)
    (hA : R.a = a0 * R.c) (hB : R.b = (1 - a0 ^ 2) * R.c) (T' : Tri)
    (hiso : dist (T'.pts 1) (T'.pts 0) = dist (T'.pts 1) (T'.pts 2))
    (hang : cornerAngle (T'.pts 1) (T'.pts 0) (T'.pts 2)
      = cornerAngle (R.Δ.pts 1) (R.Δ.pts 0) (R.Δ.pts 2)) :
    ∃ (s : ℝ) (hs : 0 < s) (M : ℕ) (D' : CongruentDissection M),
      D'.target.carrier = T'.carrier ∧ D'.model.Congruent (scaleTri s hs.ne' R.Δ) := by
  obtain ⟨T, q, hq, M, C, hC1, hC2, hiso0, hang0⟩ := fig4_bridge R a0 ha0q ha1q hA hB
  have hb : ∀ S : Tri, dist (S.pts 1) (S.pts 0) = dist (S.pts 1) (S.pts 2) →
      ∠ (S.pts 0) (S.pts 2) (S.pts 1) = ∠ (S.pts 1) (S.pts 0) (S.pts 2) := by
    intro S h
    rw [angle_comm (S.pts 0) (S.pts 2) (S.pts 1)]
    exact (angle_eq_angle_of_dist_eq h).symm
  obtain ⟨s, hs, D', h1, h2⟩ := transport_region R.Δ T q hq M C hC1 hC2 T' 1 0 2 (by decide) (by decide)
    (by decide) (hang0.trans hang.symm)
    (by rw [hb T hiso0, hb T' hiso]; exact hang0.trans hang.symm)
  exact ⟨s, hs, M, D', h1, h2⟩

/-- Witness: the tile `(2, 3, 4)` (`a0 = 1/2`, `R.c = 4`): every hypothesis of `fig4_bridge` holds, so the picture proves `Thm24First R234`. -/
theorem fig4_bridge_witness : Thm24First Erdos634.LaczL24.R234 :=
  fig4_bridge Erdos634.LaczL24.R234 (1 / 2) (by norm_num) (by norm_num)
    (by show (2 : ℚ) = 1 / 2 * 4; norm_num) (by show (3 : ℚ) = (1 - (1 / 2) ^ 2) * 4; norm_num)

end Erdos634.L95C.F4
#print axioms Erdos634.L95C.F4.fig4_bridge
#print axioms Erdos634.L95C.F4.fig4_any
#print axioms Erdos634.L95C.F4.fig4_bridge_witness
