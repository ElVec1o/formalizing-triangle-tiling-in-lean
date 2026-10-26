import Erdos634.Draft.L95CFig7EBr2
import Erdos634.Draft.L95CFig7SBr2
import Erdos634.Draft.LaczFormalL34Final

/-!
# L95C Fig7Bridge: the fifth and the second picture of Fig. 7 give the printed cases (2 alpha, 2 beta, alpha+beta) and (alpha+beta)^3 of Theorem 2.5 for every rational tile (Stage C5 bridge, 2026-10-26)

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) 79-94, Thm 2.5, Fig. 7), Beeson (arXiv 1206.2229), Beeson-Zhang, Zhang, Roșu, Paliy, Herdt, Mihaletzky.
`equi_bridge_all` and `theta_bridge_all` have the statements of `LaczL33.equi_all` and `LaczL30.theta_all`: for `b < a` the picture of Fig. 7 (`equi_bridge_lt`, `theta_bridge_lt`: `L95CFig7EBr2`,
`L95CFig7SBr2`), for `a < b` the same picture for the tile `R.sw01` (`alpha <-> beta`; `a = b` is impossible for a rational tile: `LaczL30.a_ne_b`).
`fig7_t5_any`, `fig7_t6_any` are the printed statements for every triangle of the shapes `(2 alpha, 2 beta, alpha+beta)` and `(alpha+beta)^3`.
-/

namespace Erdos634.L95C.Fig7

open Erdos634.Geometry Erdos634.CertCoord Erdos634.LaczL22 Erdos634.LaczL21 Erdos634.LaczL30

theorem equi_bridge_all (R : RTri) (hγ : R.a ^ 2 + R.a * R.b + R.b ^ 2 = R.c ^ 2) :
    ∃ T : Tri, RatSimDiss R.Δ T.carrier ∧ IsRationalTri T ∧
      cornerAngle (T.pts 1) (T.pts 0) (T.pts 2) = Real.pi / 3 ∧
      cornerAngle (T.pts 2) (T.pts 1) (T.pts 0) = Real.pi / 3 ∧
      cornerAngle (T.pts 0) (T.pts 2) (T.pts 1) = Real.pi / 3 := by
  rcases lt_trichotomy R.b R.a with hab | hab | hab
  · exact Erdos634.L95C.E7.equi_bridge_lt R hγ hab
  · exact absurd hab.symm (a_ne_b R hγ)
  · have hγ' : R.sw01.a ^ 2 + R.sw01.a * R.sw01.b + R.sw01.b ^ 2 = R.sw01.c ^ 2 := by
      simp only [RTri.sw01]; linarith [hγ]
    have hlt : R.sw01.b < R.sw01.a := by simp only [RTri.sw01]; exact hab
    obtain ⟨T, h1, h2, a1, a2, a3⟩ := Erdos634.L95C.E7.equi_bridge_lt R.sw01 hγ' hlt
    exact ⟨T, RatSimDiss.relabel (Δ := R.Δ) (Equiv.swap 0 1) h1, h2, a1, a2, a3⟩

theorem theta_bridge_all (R : RTri) (hγ : R.a ^ 2 + R.a * R.b + R.b ^ 2 = R.c ^ 2) :
    ∃ T : Tri, RatSimDiss R.Δ T.carrier ∧ IsRationalTri T ∧ ThetaShape R T := by
  rcases lt_trichotomy R.b R.a with hab | hab | hab
  · exact Erdos634.L95C.S7.theta_bridge_lt R hγ hab
  · exact absurd hab.symm (a_ne_b R hγ)
  · have hγ' : R.sw01.a ^ 2 + R.sw01.a * R.sw01.b + R.sw01.b ^ 2 = R.sw01.c ^ 2 := by
      simp only [RTri.sw01]; linarith [hγ]
    have hlt : R.sw01.b < R.sw01.a := by simp only [RTri.sw01]; exact hab
    obtain ⟨T0, h1, h2, a1, a2, a3⟩ := Erdos634.L95C.S7.theta_bridge_lt R.sw01 hγ' hlt
    have e0 : (Equiv.swap (0 : Fin 3) 1) 0 = 1 := by decide
    have e1 : (Equiv.swap (0 : Fin 3) 1) 1 = 0 := by decide
    have e2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
    have hcar : (T0.relabel (Equiv.swap 0 1)).carrier = T0.carrier := by
      show convexHull ℝ (Set.range (T0.pts ∘ (Equiv.swap 0 1))) = convexHull ℝ (Set.range T0.pts)
      rw [(Equiv.swap (0 : Fin 3) 1).surjective.range_comp T0.pts]
    refine ⟨T0.relabel (Equiv.swap 0 1), ?_, ?_, ?_⟩
    · rw [hcar]; exact RatSimDiss.relabel (Δ := R.Δ) (Equiv.swap 0 1) h1
    · intro j k
      obtain ⟨s, hs⟩ := h2 ((Equiv.swap 0 1) j) ((Equiv.swap 0 1) k)
      exact ⟨s, hs⟩
    · have hα : cornerAngle (R.sw01.Δ.pts 1) (R.sw01.Δ.pts 0) (R.sw01.Δ.pts 2)
          = cornerAngle (R.Δ.pts 0) (R.Δ.pts 1) (R.Δ.pts 2) := by
        simp only [RTri.sw01, Tri.relabel_pts, e0, e1, e2]
      have hβ : cornerAngle (R.sw01.Δ.pts 0) (R.sw01.Δ.pts 1) (R.sw01.Δ.pts 2)
          = cornerAngle (R.Δ.pts 1) (R.Δ.pts 0) (R.Δ.pts 2) := by
        simp only [RTri.sw01, Tri.relabel_pts, e0, e1, e2]
      rw [hα] at a1
      rw [hβ] at a2
      refine ⟨?_, ?_, ?_⟩
      · show cornerAngle (T0.pts ((Equiv.swap 0 1) 1)) (T0.pts ((Equiv.swap 0 1) 0)) (T0.pts ((Equiv.swap 0 1) 2)) = _
        rw [e0, e1, e2]
        unfold cornerAngle at a2 ⊢
        rw [EuclideanGeometry.angle_comm]; exact a2
      · show cornerAngle (T0.pts ((Equiv.swap 0 1) 2)) (T0.pts ((Equiv.swap 0 1) 1)) (T0.pts ((Equiv.swap 0 1) 0)) = _
        rw [e0, e1, e2]
        unfold cornerAngle at a1 ⊢
        rw [EuclideanGeometry.angle_comm]; exact a1
      · show cornerAngle (T0.pts ((Equiv.swap 0 1) 0)) (T0.pts ((Equiv.swap 0 1) 2)) (T0.pts ((Equiv.swap 0 1) 1)) = _
        rw [e0, e1, e2]
        unfold cornerAngle at a3 ⊢
        rw [EuclideanGeometry.angle_comm]; exact a3

/-- Printed Theorem 2.5, triple `(2 alpha, 2 beta, alpha + beta)`, for every rational tile `R` with `gamma = 2 pi/3`, from the picture. -/
theorem fig7_t5_any (R : RTri) (hγ : R.a ^ 2 + R.a * R.b + R.b ^ 2 = R.c ^ 2) (T' : Tri)
    (h1 : cornerAngle (T'.pts 1) (T'.pts 0) (T'.pts 2)
      = cornerAngle (R.Δ.pts 1) (R.Δ.pts 0) (R.Δ.pts 2) + cornerAngle (R.Δ.pts 1) (R.Δ.pts 0) (R.Δ.pts 2))
    (h2 : cornerAngle (T'.pts 2) (T'.pts 1) (T'.pts 0)
      = cornerAngle (R.Δ.pts 0) (R.Δ.pts 1) (R.Δ.pts 2) + cornerAngle (R.Δ.pts 0) (R.Δ.pts 1) (R.Δ.pts 2)) :
    LaczL28.Dissectable R T' := by
  obtain ⟨T, hT, -, g1, g2, -⟩ := theta_bridge_all R hγ
  exact Erdos634.LaczL32.any_of_rsd R T hT T' (h1.trans g1.symm) (h2.trans g2.symm)

/-- Printed Theorem 2.5, triple `(alpha+beta, alpha+beta, alpha+beta)`, for every rational tile `R` with `gamma = 2 pi/3`, from the picture. -/
theorem fig7_t6_any (R : RTri) (hγ : R.a ^ 2 + R.a * R.b + R.b ^ 2 = R.c ^ 2) (T' : Tri)
    (h1 : cornerAngle (T'.pts 1) (T'.pts 0) (T'.pts 2) = Real.pi / 3)
    (h2 : cornerAngle (T'.pts 2) (T'.pts 1) (T'.pts 0) = Real.pi / 3) :
    LaczL28.Dissectable R T' := by
  obtain ⟨T, hT, -, g1, g2, -⟩ := equi_bridge_all R hγ
  exact Erdos634.LaczL32.any_of_rsd R T hT T' (h1.trans g1.symm) (h2.trans g2.symm)

end Erdos634.L95C.Fig7
#print axioms Erdos634.L95C.Fig7.theta_bridge_all
#print axioms Erdos634.L95C.Fig7.equi_bridge_all
#print axioms Erdos634.L95C.Fig7.fig7_t5_any
#print axioms Erdos634.L95C.Fig7.fig7_t6_any
