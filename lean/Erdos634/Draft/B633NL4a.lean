import Erdos634.Draft.SumTwoSquares
import Erdos634.Draft.LaczFormalSWWWit
import Mathlib
import Erdos634.Draft.LaczFormalSWWExist

/-!
# B633NL4a: the Snover-Waiveris-Williams `a^2 + b^2` dissection with its EXPLICIT target and model

NOTE, UNAUDITED.  Credit: Snover-Waiveris-Williams (Discrete Math 91 (1991)), Golomb, Beeson, Beeson-Rosu, Zhang, Laczkovich.  This is `LaczFormal.sww_sumsq_exists` (copied proof, 2026-10-26) with two more conclusions: the vertices of the target
(the right triangle `(a^2, ab), (0,0), (a^2 + b^2, 0)`) and of the tile (`(0, b), (a, 0), (0, 0)`) are exposed, which the original statement hides.  Used for the Theorem 3 witness (B633NL4b).
-/
open scoped Classical
open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.RWGlue Erdos634.Draft.RWEast
  Erdos634.Draft.RAAssemble Erdos634.TilePlacement Erdos634.Draft.TheoremPConditional
  Erdos634.Draft.SumTwoSquares Erdos634.Draft.G3CAng
open Erdos634.RouteOneCrossing (selfDissection)

namespace Erdos634.Draft.B633NL4a
open Erdos634.Draft.LaczFormal

theorem sww_explicit (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ∃ D : CongruentDissection (a * a + b * b), SimilarTM D ∧ RightLegs D a b ∧
      (∀ k : Fin 3, D.target.pts k = (![mkPt ((a : ℝ) ^ 2) ((a : ℝ) * b), mkPt 0 0, mkPt ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) 0] : Fin 3 → Plane) k) ∧
      (∀ k : Fin 3, D.model.pts k = (![mkPt 0 (b : ℝ), mkPt (a : ℝ) 0, mkPt 0 0] : Fin 3 → Plane) k) := by
  have hA : (0 : ℝ) < a := by exact_mod_cast ha
  have hB : (0 : ℝ) < b := by exact_mod_cast hb
  set A : ℝ := (a : ℝ) with hAdef
  set B : ℝ := (b : ℝ) with hBdef
  set NN : ℝ := A ^ 2 + B ^ 2 with hNN
  have hNpos : 0 < NN := by positivity
  set c : ℝ := Real.sqrt NN with hc
  have hcpos : 0 < c := Real.sqrt_pos.mpr hNpos
  have hcsq : c ^ 2 = NN := Real.sq_sqrt hNpos.le
  have hAB := mul_pos hA hB
  have dT : det3 (A ^ 2) (A * B) 0 0 NN 0 ≠ 0 := by
    unfold det3; nlinarith [mul_pos (mul_pos hA hA) hAB, mul_pos hAB (mul_pos hB hB)]
  have dT1 : det3 (A ^ 2) (A * B) 0 0 (A ^ 2) 0 ≠ 0 := by
    unfold det3; nlinarith [mul_pos (mul_pos hA hA) hAB]
  have dT2 : det3 (A ^ 2) (A * B) (A ^ 2) 0 NN 0 ≠ 0 := by
    unfold det3; nlinarith [mul_pos hAB (mul_pos hB hB)]
  have dM1 : det3 0 B A 0 0 0 ≠ 0 := by unfold det3; nlinarith
  have dM2 : det3 A 0 0 0 0 B ≠ 0 := by unfold det3; nlinarith
  set T : Tri := mkTri (A ^ 2) (A * B) 0 0 NN 0 dT
  set T1 : Tri := mkTri (A ^ 2) (A * B) 0 0 (A ^ 2) 0 dT1
  set T2 : Tri := mkTri (A ^ 2) (A * B) (A ^ 2) 0 NN 0 dT2
  set M1 : Tri := mkTri 0 B A 0 0 0 dM1
  set M2 : Tri := mkTri A 0 0 0 0 B dM2
  have hM21 : M2.Congruent M1 := by
    refine (M2.congruent_relabel (finRotate 3).symm).trans ?_
    refine SssCongruent.congruent_of_dist_three ?_ ?_ ?_ <;> rfl
  have ac : dist (mkPt (0 : ℝ) B) (mkPt A 0) = c := dsq _ _ _ _ _ hcpos.le (by rw [hcsq]; ring)
  -- piece 1: (R, P, F) = a · M1
  obtain ⟨E1, hE1, hE1m⟩ := ladder_piece M1 M1 T1 a ha (Tri.Congruent.refl M1)
    (by
      show dist (mkPt (A ^ 2) (A * B)) (mkPt 0 0) = (a : ℝ) * dist (mkPt (0 : ℝ) B) (mkPt A 0)
      rw [ac]; exact dsq _ _ _ _ _ (by positivity) (by rw [mul_pow, hcsq]; ring))
    (by
      show dist (mkPt (0 : ℝ) 0) (mkPt (A ^ 2) 0) = (a : ℝ) * dist (mkPt A 0) (mkPt (0 : ℝ) 0)
      rw [dsq A 0 0 0 A hA.le (by ring)]
      exact dsq _ _ _ _ _ (by positivity) (by ring))
    (by
      show dist (mkPt (A ^ 2) 0) (mkPt (A ^ 2) (A * B)) = (a : ℝ) * dist (mkPt (0 : ℝ) 0) (mkPt 0 B)
      rw [dsq 0 0 0 B B hB.le (by ring)]
      exact dsq _ _ _ _ _ (by positivity) (by ring))
  -- piece 2: (R, F, Q) = b · M2 (M2 ≅ M1)
  obtain ⟨E2, hE2, hE2m⟩ := ladder_piece M2 M1 T2 b hb hM21
    (by
      show dist (mkPt (A ^ 2) (A * B)) (mkPt (A ^ 2) 0) = (b : ℝ) * dist (mkPt A (0 : ℝ)) (mkPt 0 0)
      rw [dsq A 0 0 0 A hA.le (by ring)]
      exact dsq _ _ _ _ _ (by positivity) (by ring))
    (by
      show dist (mkPt (A ^ 2) (0 : ℝ)) (mkPt NN 0) = (b : ℝ) * dist (mkPt (0 : ℝ) 0) (mkPt 0 B)
      rw [dsq 0 0 0 B B hB.le (by ring)]
      exact dsq _ _ _ _ _ (by positivity) (by rw [hNN]; ring))
    (by
      show dist (mkPt NN (0 : ℝ)) (mkPt (A ^ 2) (A * B)) = (b : ℝ) * dist (mkPt (0 : ℝ) B) (mkPt A 0)
      rw [ac]
      exact dsq _ _ _ _ _ (by positivity) (by rw [mul_pow, hcsq, hNN]; ring))
  have hlm : AffineMap.lineMap (mkPt (0 : ℝ) 0) (mkPt NN 0) (A ^ 2 / NN) = mkPt (A ^ 2) 0 := by
    rw [lm]; congr 1; field_simp; ring
  have ht0 : 0 < A ^ 2 / NN := by positivity
  have ht1 : A ^ 2 / NN < 1 := by
    rw [div_lt_one hNpos, hNN]; nlinarith [pow_pos hB 2]
  obtain ⟨D, hDt, hDm⟩ := glue_two T T1 T2 (A ^ 2 / NN) ht0 ht1
    (by show mkPt (A ^ 2) (A * B) = mkPt (A ^ 2) (A * B); rfl)
    (by show mkPt (0 : ℝ) 0 = mkPt 0 0; rfl)
    (by show mkPt (A ^ 2) (0 : ℝ) = AffineMap.lineMap (mkPt (0 : ℝ) 0) (mkPt NN 0) (A ^ 2 / NN); rw [hlm])
    (by show mkPt (A ^ 2) (A * B) = mkPt (A ^ 2) (A * B); rfl)
    (by show mkPt (A ^ 2) (0 : ℝ) = AffineMap.lineMap (mkPt (0 : ℝ) 0) (mkPt NN 0) (A ^ 2 / NN); rw [hlm])
    (by show mkPt NN (0 : ℝ) = mkPt NN 0; rfl)
    E1 E2 (by rw [hE2m, hE1m]; exact Tri.Congruent.refl _) hE1 hE2
  have hn : a * a * 1 + b * b * 1 = a * a + b * b := by ring
  have hmod : D.model = M1 := hDm.trans hE1m
  have oM0 : M1.oppLen 0 = A := by
    show dist (mkPt A (0 : ℝ)) (mkPt 0 0) = A
    exact dsq _ _ _ _ _ hA.le (by ring)
  have oM1 : M1.oppLen 1 = B := by
    show dist (mkPt (0 : ℝ) 0) (mkPt 0 B) = B
    exact dsq _ _ _ _ _ hB.le (by ring)
  have oM2 : M1.oppLen 2 = c := by
    show dist (mkPt (0 : ℝ) B) (mkPt A 0) = c
    exact ac
  have oT0 : T.oppLen 0 = c * c := by
    show dist (mkPt (0 : ℝ) 0) (mkPt NN 0) = c * c
    exact dsq _ _ _ _ _ (by positivity) (by rw [mul_pow, hcsq, hNN]; ring)
  have oT1 : T.oppLen 1 = c * B := by
    show dist (mkPt NN (0 : ℝ)) (mkPt (A ^ 2) (A * B)) = c * B
    exact dsq _ _ _ _ _ (by positivity) (by rw [mul_pow, hcsq, hNN]; ring)
  have oT2 : T.oppLen 2 = c * A := by
    show dist (mkPt (A ^ 2) (A * B)) (mkPt 0 0) = c * A
    exact dsq _ _ _ _ _ (by positivity) (by rw [mul_pow, hcsq, hNN]; ring)
  have hsim : SimilarTM D := by
    refine ⟨c, Equiv.swap 0 2, fun k => ?_⟩
    rw [hDt, hmod]
    have hh : ∀ k, T.oppLen k = c * M1.oppLen (Equiv.swap (0 : Fin 3) 2 k) := by
      intro k; fin_cases k
      · show T.oppLen 0 = c * M1.oppLen (Equiv.swap (0 : Fin 3) 2 0)
        rw [show Equiv.swap (0 : Fin 3) 2 0 = 2 by decide, oT0, oM2]
      · show T.oppLen 1 = c * M1.oppLen (Equiv.swap (0 : Fin 3) 2 1)
        rw [show Equiv.swap (0 : Fin 3) 2 1 = 1 by decide, oT1, oM1]
      · show T.oppLen 2 = c * M1.oppLen (Equiv.swap (0 : Fin 3) 2 2)
        rw [show Equiv.swap (0 : Fin 3) 2 2 = 0 by decide, oT2, oM0]
    exact ⟨angle_of_opp T M1 c hcpos _ hh k, hh k⟩
  have hc0 : Real.cos (M1.angleAt 2) = 0 := by
    rw [cos_angleAt_opp M1 2 (by rw [show (2 : Fin 3) + 1 = 0 from rfl, oM0]; exact hA)
      (by rw [show (2 : Fin 3) + 2 = 1 from rfl, oM1]; exact hB)]
    rw [show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl, oM0, oM1, oM2, hcsq, hNN]
    ring
  have hright : M1.angleAt 2 = Real.pi / 2 :=
    Real.injOn_cos (Erdos634.Draft.FluxPaperWitness.cornerAngle_mem' _ _ _)
      ⟨by positivity, by linarith [Real.pi_pos]⟩ (hc0.trans Real.cos_pi_div_two.symm)
  have key : ∃ D : CongruentDissection (a * a * 1 + b * b * 1), SimilarTM D ∧ RightLegs D a b ∧
      (∀ k : Fin 3, D.target.pts k = (![mkPt ((a : ℝ) ^ 2) ((a : ℝ) * b), mkPt 0 0, mkPt ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) 0] : Fin 3 → Plane) k) ∧
      (∀ k : Fin 3, D.model.pts k = (![mkPt 0 (b : ℝ), mkPt (a : ℝ) 0, mkPt 0 0] : Fin 3 → Plane) k) := by
    refine ⟨D, hsim, ⟨0, 1, 2, by decide, by decide, by decide, by rw [hmod]; exact hright, ?_⟩, ?_, ?_⟩
    · rw [hmod, oM0, oM1]
      simp only [hAdef, hBdef]; ring
    · intro k; rw [hDt]; fin_cases k <;> rfl
    · intro k; rw [hmod]; fin_cases k <;> rfl
  rw [hn] at key
  exact key


end Erdos634.Draft.B633NL4a

#print axioms Erdos634.Draft.B633NL4a.sww_explicit
