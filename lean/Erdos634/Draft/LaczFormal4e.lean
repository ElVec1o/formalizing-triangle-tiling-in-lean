-- Draft/LaczFormal4e.lean -- Laczkovich, Discrete Math. 140 (1995), THEOREM 4.1 for a dissection of a triangle T into triangles with the angles (alpha, beta, gamma), NOT nec. congruent:
--   `thm41_sim` : if alpha, beta, gamma are not all rational multiples of pi, then for a suitable permutation sigma of the tile angles and an ordering rho of the target angles, one of the printed cases (i)-(vi) holds (`Out`):
--       (i) the angles of T are alpha, beta, gamma;  (ii) gamma = pi/2 and they are alpha, alpha, 2 beta;  (iii) alpha = pi/3, T equilateral;  (iv) gamma = 2 alpha, they are alpha, alpha, pi - 2 alpha;
--       (v) beta = (pi - 3 alpha)/2, gamma = (pi + alpha)/2 and the angles are one of the five triples (1);  (vi) gamma = 2 pi/3 and they are one of the six triples (2)  (the triples as read from the txt of DM 140 p. 82-83).
--   Hypothesis: `SimRD N` (the pieces are triangles with the angles of `model`, in any order; sizes arbitrary) dissecting T.  Route: `stile_identity` (vertex angle sums, exactly N angles of each type) + `arith41` (Cramer lemma + integer case analysis).
--   `thm41_witness` : the hypotheses are satisfiable (the certified 143-tiling by the tile (3,5,7), a congruent special case; angle alpha is not a rational multiple of pi).
-- NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 4.1), Beeson, Beeson-Zhang.
import Erdos634.Draft.LaczFormal4a
import Erdos634.Draft.LaczFormal4d
import Erdos634.Draft.LaczFormalBZL7d7

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.RG Erdos634.Draft.G3CAng Erdos634.Draft.TheoremPConditional

namespace Erdos634.Draft.LaczFormal4

theorem thm41_sim {N : ℕ} (D : Erdos634.Draft.LaczFormal.RG.SimRD N) (T : Tri) (hreg : D.region = T.carrier)
    (hnot : ¬ ∀ l, ∃ q : ℚ, D.model.angleAt l = q * Real.pi) :
    ∃ σ ρ : Equiv.Perm (Fin 3), Out (D.model.angleAt (σ 0)) (D.model.angleAt (σ 1)) (D.model.angleAt (σ 2))
      (T.angleAt (ρ 0)) (T.angleAt (ρ 1)) (T.angleAt (ρ 2)) := by
  obtain ⟨c, ρ, hT, hvc⟩ := stile_identity D T hreg
  have hsumA : T.angleAt (ρ 0) + T.angleAt (ρ 1) + T.angleAt (ρ 2) = Real.pi := by
    have := Equiv.sum_comp ρ (fun k => T.angleAt k)
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at this
    linarith [Erdos634.Draft.LaczFormal.angleAt_sum T]
  obtain ⟨σ, hσ⟩ := arith41 (fun l => D.model.angleAt l) (fun i => T.angleAt (ρ i)) c
    (fun l => Erdos634.MarchFlank.cornerAngle_pos D.model l) (Erdos634.Draft.LaczFormal.angleAt_sum D.model)
    (by simpa using hnot) (fun i => hT i) (fun i => Erdos634.MarchFlank.cornerAngle_pos T (ρ i)) hsumA hvc
  exact ⟨σ, ρ, hσ⟩

/-- A congruent dissection is a similar-pieces dissection. -/
noncomputable def toSimRD {N : ℕ} (D : CongruentRegionDissection N) : Erdos634.Draft.LaczFormal.RG.SimRD N where
  toRegionDissection := D.toRegionDissection
  model := D.model
  angles_match := by
    obtain ⟨idx, -, hidxA⟩ := exists_idx_both D
    exact fun i => ⟨idx i, fun v => hidxA i v⟩

/-- **Non-vacuity**: the hypotheses of `thm41_sim` hold for the kernel-checked 143-tiling (tile (3,5,7); congruent special case). -/
theorem thm41_witness : ∃ (D : Erdos634.Draft.LaczFormal.RG.SimRD 143) (T : Tri), D.region = T.carrier ∧
    (¬ ∀ l, ∃ q : ℚ, D.model.angleAt l = q * Real.pi) ∧
    ∃ σ ρ : Equiv.Perm (Fin 3), Out (D.model.angleAt (σ 0)) (D.model.angleAt (σ 1)) (D.model.angleAt (σ 2))
      (T.angleAt (ρ 0)) (T.angleAt (ρ 1)) (T.angleAt (ρ 2)) := by
  obtain ⟨D, t01, t12, t20, m01, m12, m20⟩ := Erdos634.R143TilingBridge.r143_dissection_shape
  have M2 : D.model.oppLen 2 = 14 * 3 :=
    Erdos634.Draft.LaczFormal.BZL7Wit.dist_of_sq (by norm_num) dist_nonneg (by rw [show (14 * 3 : ℝ) ^ 2 = 1764 by norm_num]; exact m01)
  have M0 : D.model.oppLen 0 = 14 * 5 :=
    Erdos634.Draft.LaczFormal.BZL7Wit.dist_of_sq (by norm_num) dist_nonneg (by rw [show (14 * 5 : ℝ) ^ 2 = 4900 by norm_num]; exact m12)
  have M1 : D.model.oppLen 1 = 14 * 7 :=
    Erdos634.Draft.LaczFormal.BZL7Wit.dist_of_sq (by norm_num) dist_nonneg (by rw [show (14 * 7 : ℝ) ^ 2 = 9604 by norm_num]; exact m20)
  set σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2 with hσ
  have σ0 : σ 0 = 2 := by decide
  have σ1 : σ 1 = 0 := by decide
  have σ2 : σ 2 = 1 := by decide
  have o0 : D.model.oppLen (σ 0) = 14 * 3 := by rw [σ0]; exact M2
  have o1 : D.model.oppLen (σ 1) = 14 * 5 := by rw [σ1]; exact M0
  have o2 : D.model.oppLen (σ 2) = 14 * 7 := by rw [σ2]; exact M1
  have cosα : Real.cos (D.model.angleAt (σ 0)) = 13 / 14 := by
    rw [cos_s0 D.model σ (by rw [o1]; norm_num) (by rw [o2]; norm_num), o0, o1, o2]; norm_num
  have α_irr : IrrPi (D.model.angleAt (σ 0)) :=
    irrPi_of_cos _ (13 / 14) (by rw [cosα]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hnot : ¬ ∀ l, ∃ q : ℚ, D.toRegion.model.angleAt l = q * Real.pi := fun h => α_irr (h (σ 0))
  refine ⟨toSimRD D.toRegion, D.target, rfl, hnot, ?_⟩
  exact thm41_sim (toSimRD D.toRegion) D.target rfl hnot

end Erdos634.Draft.LaczFormal4

#print axioms Erdos634.Draft.LaczFormal4.thm41_sim
#print axioms Erdos634.Draft.LaczFormal4.thm41_witness
