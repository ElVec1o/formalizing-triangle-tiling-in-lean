import Erdos634.Draft.LaczFormalBZL7a

-- Draft/LaczFormalBZL7k2.lean -- sharpening of `bz_L7_polygon_sides` (BZL7a): the hexagon branch Concl6 (Laczkovich Thm 2.1 (vi)) already forces Comm a b (law of sines).
--   `comm_ab_of_concl6`     : Concl6 ==> Comm a b  (sin a / sin b rational + law of sines).
--   `bz_L7_polygon_sharp`   : regular PolyTiling, gamma = 2pi/3, alpha not in Q pi ==> Concl1 (M = 4)  \/  (Comm a b /\ Comm a c)  \/  (M = 6 /\ Comm a b /\ rational hexagon).
-- NOT claimed: Comm a c in the hexagon branch (law of cosines c^2 = a^2 + ab + b^2 with a/b = rho rational: c/a commensurable iff 1 + rho + rho^2 is a rational square; no argument excludes it);
-- non-regular polygon tilings (DCG48 Lemma 3.8 uses perpendicular corners of a parallelogram, does not transfer).  NOTE, UNAUDITED.
-- Credit: Beeson-Zhang (arXiv 2604.01314), Laczkovich (DCG 48 (2012) Thm 2.1, Lemma 3.8).

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement

namespace Erdos634.Draft.LaczFormal.RG

variable {N M : ℕ} [NeZero M]

theorem comm_ab_of_concl6 (T : PolyTiling N M) (h : Concl6 T.C T.P) : Comm (slen T.C 0) (slen T.C 1) := by
  obtain ⟨-, -, -, -, -, q, hq⟩ := h
  obtain ⟨r1, -⟩ := slen_sin_rel' T.C
  have h1 : Real.sin (angleAt T.C.model 1) * slen T.C 0 = Real.sin (angleAt T.C.model 0) * slen T.C 1 := r1
  have hsum : T.C.model.angleAt 0 + T.C.model.angleAt 1 + T.C.model.angleAt 2 = Real.pi := Erdos634.Draft.LaczFormal.angleAt_sum T.C.model
  have p0 : 0 < T.C.model.angleAt 0 := model_angle_pos' T.C 0
  have p1 : 0 < T.C.model.angleAt 1 := model_angle_pos' T.C 1
  have p2 : 0 < T.C.model.angleAt 2 := model_angle_pos' T.C 2
  have s0 : 0 < Real.sin (angleAt T.C.model 0) := Real.sin_pos_of_pos_of_lt_pi (model_angle_pos' T.C 0) (show T.C.model.angleAt 0 < Real.pi by linarith)
  have s1 : 0 < Real.sin (angleAt T.C.model 1) := Real.sin_pos_of_pos_of_lt_pi (model_angle_pos' T.C 1) (show T.C.model.angleAt 1 < Real.pi by linarith)
  have hq' : Real.sin (angleAt T.C.model 0) = (q : ℝ) * Real.sin (angleAt T.C.model 1) := by
    field_simp at hq; linarith
  have hqpos : (0 : ℝ) < q := by
    by_contra hn; push Not at hn
    have : (q : ℝ) * Real.sin (angleAt T.C.model 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hn s1.le
    linarith
  have hqp : 0 < q := by exact_mod_cast hqpos
  refine ⟨q.den, q.num.toNat, q.den_pos, ?_, ?_⟩
  · have : 0 < q.num := Rat.num_pos.mpr hqp
    omega
  · have hn : ((q.num.toNat : ℤ) : ℝ) = (q.num : ℝ) := by
      have : 0 ≤ q.num := (Rat.num_pos.mpr hqp).le
      exact_mod_cast Int.toNat_of_nonneg this
    have hn' : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by exact_mod_cast hn
    rw [hn']
    have hqe : (q : ℝ) * q.den = q.num := by
      have := Rat.mul_den_eq_num q
      exact_mod_cast this
    have : Real.sin (angleAt T.C.model 1) * slen T.C 0 = (q : ℝ) * Real.sin (angleAt T.C.model 1) * slen T.C 1 := by
      rw [h1, hq']
    have h3 : slen T.C 0 = (q : ℝ) * slen T.C 1 := by
      apply mul_left_cancel₀ s1.ne'
      linarith
    rw [← hqe, h3]; ring

theorem bz_L7_polygon_sharp (T : PolyTiling N M) (hreg : RegularPQ T.C) (hγ : angleAt T.C.model 2 = 2 * Real.pi / 3)
    (hα : ¬ ∃ r : ℚ, angleAt T.C.model 0 = (r : ℝ) * Real.pi) :
    Concl1 T.C T.P ∨ (Comm (slen T.C 0) (slen T.C 1) ∧ Comm (slen T.C 0) (slen T.C 2)) ∨
      (M = 6 ∧ Comm (slen T.C 0) (slen T.C 1) ∧ RationalPoly T.P) := by
  rcases bz_L7_polygon_sides T hreg hγ hα with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨h.1, comm_ab_of_concl6 T h, h.2.1⟩)

end Erdos634.Draft.LaczFormal.RG

#print axioms Erdos634.Draft.LaczFormal.RG.comm_ab_of_concl6
#print axioms Erdos634.Draft.LaczFormal.RG.bz_L7_polygon_sharp
