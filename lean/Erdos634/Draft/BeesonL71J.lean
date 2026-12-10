import Erdos634.Draft.BeesonL71H
import Erdos634.Draft.BeesonL71C
import Erdos634.MarchFlank

/-!
# Beeson 1206.1974 v7, Lemma 7.1, chunk J: model facts of the right tile

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.1), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

Model of the right tile: `kR` is the model index of the right angle (`mA D kR = pi/2`), `c = |model (kR+1) model (kR+2)|` the hypotenuse.
`model_facts`: the three model angles are pairwise distinct as soon as `mA D (kR+1) <> mA D (kR+2)` (EXTRA HYPOTHESIS `alpha <> beta`: in the printed
odd-multiple case `m = 1` one has `alpha = beta`, not covered in this file; covered by `BeesonL71O.lemma71_fan_iso` / `vertex_pattern_iso`; recorded in PRINTED_ISSUES.md), and each leg is shorter than `c`.
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.CertCoord Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.BeesonFan

namespace Erdos634.Draft.BeesonL71

variable {N : ℕ}

theorem mA_pos (D : CongruentDissection N) (j : Fin 3) : 0 < mA D j := Erdos634.MarchFlank.cornerAngle_pos D.model j

theorem mA_rot (D : CongruentDissection N) (k : Fin 3) : mA D k + mA D (k + 1) + mA D (k + 2) = Real.pi := by
  have h := mA_sum D
  fin_cases k
  · simpa using h
  · have e1 : (1 : Fin 3) + 1 = 2 := by decide
    have e2 : (1 : Fin 3) + 2 = 0 := by decide
    simp only [Fin.isValue, Fin.mk_one, e1, e2]; show mA D 1 + mA D 2 + mA D 0 = _; linarith
  · have e1 : (2 : Fin 3) + 1 = 0 := by decide
    have e2 : (2 : Fin 3) + 2 = 1 := by decide
    show mA D 2 + mA D (2 + 1) + mA D (2 + 2) = _
    rw [e1, e2]; linarith

theorem model_facts (D : CongruentDissection N) (kR : Fin 3) (hR : mA D kR = Real.pi / 2)
    (hαβ : mA D (kR + 1) ≠ mA D (kR + 2)) :
    (∀ k, mA D k = mA D (kR + 1) → k = kR + 1) ∧ (∀ k, mA D k = mA D (kR + 2) → k = kR + 2) ∧
    (∀ k, mA D k = mA D kR → k = kR) ∧
    dist (D.model.pts kR) (D.model.pts (kR + 1)) < dist (D.model.pts (kR + 1)) (D.model.pts (kR + 2)) ∧
    dist (D.model.pts kR) (D.model.pts (kR + 2)) < dist (D.model.pts (kR + 1)) (D.model.pts (kR + 2)) := by
  have hs := mA_rot D kR
  have p1 := mA_pos D (kR + 1)
  have p2 := mA_pos D (kR + 2)
  have hk3 : ∀ k : Fin 3, k = kR ∨ k = kR + 1 ∨ k = kR + 2 :=
    (by decide : ∀ k kR : Fin 3, k = kR ∨ k = kR + 1 ∨ k = kR + 2) |> fun h k => h k kR
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    rcases hk3 k with rfl | rfl | rfl
    · exfalso; rw [hR] at hk; linarith
    · rfl
    · exact absurd hk.symm hαβ
  · intro k hk
    rcases hk3 k with rfl | rfl | rfl
    · exfalso; rw [hR] at hk; linarith
    · exact absurd hk hαβ
    · rfl
  · intro k hk
    rcases hk3 k with rfl | rfl | rfl
    · rfl
    · exfalso; rw [hR] at hk; linarith
    · exfalso; rw [hR] at hk; linarith
  · have hang : EuclideanGeometry.angle (D.model.pts (kR + 1)) (D.model.pts kR) (D.model.pts (kR + 2)) = Real.pi / 2 := hR
    have hp := (EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two _ _ _).mpr hang
    have hinj := D.model.indep.injective
    have h2 : 0 < dist (D.model.pts (kR + 2)) (D.model.pts kR) :=
      dist_pos.mpr fun h => (by decide : ∀ k : Fin 3, k + 2 ≠ k) kR (hinj h)
    have h1 : 0 < dist (D.model.pts (kR + 1)) (D.model.pts kR) :=
      dist_pos.mpr fun h => (by decide : ∀ k : Fin 3, k + 1 ≠ k) kR (hinj h)
    rw [dist_comm (D.model.pts kR)]
    nlinarith [dist_nonneg (x := D.model.pts (kR + 1)) (y := D.model.pts (kR + 2))]
  · have hang : EuclideanGeometry.angle (D.model.pts (kR + 1)) (D.model.pts kR) (D.model.pts (kR + 2)) = Real.pi / 2 := hR
    have hp := (EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two _ _ _).mpr hang
    have hinj := D.model.indep.injective
    have h2 : 0 < dist (D.model.pts (kR + 2)) (D.model.pts kR) :=
      dist_pos.mpr fun h => (by decide : ∀ k : Fin 3, k + 2 ≠ k) kR (hinj h)
    have h1 : 0 < dist (D.model.pts (kR + 1)) (D.model.pts kR) :=
      dist_pos.mpr fun h => (by decide : ∀ k : Fin 3, k + 1 ≠ k) kR (hinj h)
    rw [dist_comm (D.model.pts kR)]
    nlinarith [dist_nonneg (x := D.model.pts (kR + 1)) (y := D.model.pts (kR + 2))]

end Erdos634.Draft.BeesonL71

#print axioms Erdos634.Draft.BeesonL71.model_facts
