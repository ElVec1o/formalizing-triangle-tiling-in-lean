import Erdos634.Draft.LaczDM140T53VA
import Erdos634.Draft.LaczFormalDM140T53d

/-!
# Laczkovich 1995 Thm 5.3 verbatim: non-vacuity witnesses (all three printed clauses)

NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 5.3), Beeson-Zhang, Beeson-Rosu.
Every hypothesis of `thm53_verbatim` is exhibited and its conclusion is obtained from it:
* `wit_c2`: the (30,30,120) triangle `witTri 0` (isosceles, not right, not equilateral): `c(T) = 2`.
* `wit_right_iso`: the right isosceles triangle `(0,0),(1,0),(0,1)`: `c(T) = 1`.
* `wit_scalene`: the (30,60,90) triangle `(0,0),(1,0),(0,sqrt 3)` (not isosceles): `c(T) = 1`.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.Draft.TheoremPConditional Erdos634.Draft.LaczFormal Erdos634.Laczkovich9
open Erdos634.Draft.FluxPaperWitness (dist_eq_of_sq)

namespace Erdos634.Laczkovich9

/-- (30,30,120): hypotheses of `thm53_verbatim` hold and `cT = 2`. -/
theorem wit_c2 :
    (RatAngles (witTri 0) ∧ ¬ EquilSides (witTri 0) ∧ IsoSides (witTri 0) ∧ ¬ RightTri (witTri 0)) ∧
    cT (witTri 0) = 2 := by
  obtain ⟨⟨-, hne, hIso, hnr⟩, -⟩ := thm53_printed_wit
  obtain ⟨a0, a1, a2⟩ := Erdos634.Draft.LaczFormal.TM3_angles
  have key : (0 : Fin 3) + (2 - 0) = 2 ∧ (1 : Fin 3) + (2 - 0) = 0 ∧ (2 : Fin 3) + (2 - 0) = 1 := by decide
  obtain ⟨k0, k1, k2⟩ := key
  have hrat : RatAngles (witTri 0) := by
    intro k
    fin_cases k
    · refine ⟨2 / 3, ?_⟩
      unfold witTri; rw [aar]
      show Erdos634.Draft.LaczFormal.TM3.angleAt ((0 : Fin 3) + (2 - 0)) = _
      rw [k0, a2]; push_cast; ring
    · refine ⟨1 / 6, ?_⟩
      unfold witTri; rw [aar]
      show Erdos634.Draft.LaczFormal.TM3.angleAt ((1 : Fin 3) + (2 - 0)) = _
      rw [k1, a0]; push_cast; ring
    · refine ⟨1 / 6, ?_⟩
      unfold witTri; rw [aar]
      show Erdos634.Draft.LaczFormal.TM3.angleAt ((2 : Fin 3) + (2 - 0)) = _
      rw [k2, a1]; push_cast; ring
  have hneq : ¬ EquilSides (witTri 0) := by
    intro h
    obtain ⟨k, hk⟩ := hne
    exact hk ((equilSides_iff_angles _).mp h k)
  exact ⟨⟨hrat, hneq, hIso, hnr⟩, (thm53_verbatim _ hrat hneq).2.2.2 ⟨hIso, hnr⟩⟩

theorem dRI : Erdos634.CertCoord.det3 0 0 1 0 0 1 ≠ 0 := by unfold Erdos634.CertCoord.det3; norm_num

noncomputable def RI : Tri := Erdos634.CertCoord.mkTri 0 0 1 0 0 1 dRI

/-- right isosceles: hypotheses hold, `IsoSides ∧ RightTri`, `cT = 1`. -/
theorem wit_right_iso :
    (RatAngles RI ∧ ¬ EquilSides RI ∧ IsoSides RI ∧ RightTri RI) ∧ cT RI = 1 := by
  have hpi := Real.pi_pos
  have o1 : RI.oppLen 1 = 1 := by
    unfold Tri.oppLen
    simp only [show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl]
    apply dist_eq_of_sq (by norm_num)
    show dist (Erdos634.CertCoord.mkPt 0 1) (Erdos634.CertCoord.mkPt 0 0) ^ 2 = 1 ^ 2
    rw [Erdos634.CertCoord.dist_sq_mkPt]; norm_num
  have o2 : RI.oppLen 2 = 1 := by
    unfold Tri.oppLen
    simp only [show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
    apply dist_eq_of_sq (by norm_num)
    show dist (Erdos634.CertCoord.mkPt 0 0) (Erdos634.CertCoord.mkPt 1 0) ^ 2 = 1 ^ 2
    rw [Erdos634.CertCoord.dist_sq_mkPt]; norm_num
  have o0 : RI.oppLen 0 ^ 2 = 2 := by
    unfold Tri.oppLen
    simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl]
    show dist (Erdos634.CertCoord.mkPt 1 0) (Erdos634.CertCoord.mkPt 0 1) ^ 2 = 2
    rw [Erdos634.CertCoord.dist_sq_mkPt]; norm_num
  have hright : RI.angleAt 0 = Real.pi / 2 := by
    apply angleAt_of_cos RI 0 _ (by positivity) (by linarith)
    rw [Erdos634.Draft.G3CAng.cos_angleAt_opp RI 0 (by rw [show (0 : Fin 3) + 1 = 1 from rfl, o1]; norm_num)
      (by rw [show (0 : Fin 3) + 2 = 2 from rfl, o2]; norm_num)]
    simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl, o1, o2, o0]
    rw [Real.cos_pi_div_two]; norm_num
  have hiso : dist (RI.pts 0) (RI.pts (0 + 1)) = dist (RI.pts 0) (RI.pts (0 + 2)) := by
    have e2 : RI.oppLen 2 = dist (RI.pts 0) (RI.pts (0 + 1)) := rfl
    have e1 : RI.oppLen 1 = dist (RI.pts 2) (RI.pts 0) := rfl
    rw [← e2, o2, show (0 : Fin 3) + 2 = 2 from rfl, dist_comm, ← e1, o1]
  have hb := (iso_sides_iff_angles RI 0).mp hiso
  have hs := RI.angleAt_sum
  simp at hs
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl] at hb
  have hrat : RatAngles RI := by
    intro k
    fin_cases k
    · exact ⟨1 / 2, by simp [hright]; ring⟩
    · exact ⟨1 / 4, by simp; linarith⟩
    · exact ⟨1 / 4, by simp; linarith⟩
  have hneq : ¬ EquilSides RI := by
    intro h
    have := (equilSides_iff_angles _).mp h 0
    rw [hright] at this; linarith
  have hIso : IsoSides RI := ⟨0, hiso⟩
  have hR : RightTri RI := ⟨0, hright⟩
  exact ⟨⟨hrat, hneq, hIso, hR⟩, (thm53_verbatim _ hrat hneq).2.2.1 (Or.inr ⟨hIso, hR⟩)⟩

theorem dSC : Erdos634.CertCoord.det3 0 0 1 0 0 (Real.sqrt 3) ≠ 0 := by
  have h0 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  unfold Erdos634.CertCoord.det3; nlinarith

noncomputable def SC : Tri := Erdos634.CertCoord.mkTri 0 0 1 0 0 (Real.sqrt 3) dSC

/-- scalene (30,60,90): hypotheses hold, not isosceles, `cT = 1`. -/
theorem wit_scalene :
    (RatAngles SC ∧ ¬ EquilSides SC ∧ ¬ IsoSides SC) ∧ cT SC = 1 := by
  have hpi := Real.pi_pos
  have h3 := s3sq
  have hp : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have o1 : SC.oppLen 1 = Real.sqrt 3 := by
    unfold Tri.oppLen
    simp only [show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl]
    apply dist_eq_of_sq (by positivity)
    show dist (Erdos634.CertCoord.mkPt 0 (Real.sqrt 3)) (Erdos634.CertCoord.mkPt 0 0) ^ 2 = Real.sqrt 3 ^ 2
    rw [Erdos634.CertCoord.dist_sq_mkPt]; nlinarith
  have o2 : SC.oppLen 2 = 1 := by
    unfold Tri.oppLen
    simp only [show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
    apply dist_eq_of_sq (by norm_num)
    show dist (Erdos634.CertCoord.mkPt 0 0) (Erdos634.CertCoord.mkPt 1 0) ^ 2 = 1 ^ 2
    rw [Erdos634.CertCoord.dist_sq_mkPt]; norm_num
  have o0 : SC.oppLen 0 = 2 := by
    unfold Tri.oppLen
    simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl]
    apply dist_eq_of_sq (by norm_num)
    show dist (Erdos634.CertCoord.mkPt 1 0) (Erdos634.CertCoord.mkPt 0 (Real.sqrt 3)) ^ 2 = 2 ^ 2
    rw [Erdos634.CertCoord.dist_sq_mkPt]; nlinarith
  have a0 : SC.angleAt 0 = Real.pi / 2 := by
    apply angleAt_of_cos SC 0 _ (by positivity) (by linarith)
    rw [Erdos634.Draft.G3CAng.cos_angleAt_opp SC 0 (by rw [show (0 : Fin 3) + 1 = 1 from rfl, o1]; positivity)
      (by rw [show (0 : Fin 3) + 2 = 2 from rfl, o2]; norm_num)]
    simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl, o1, o2, o0]
    rw [Real.cos_pi_div_two]; field_simp; nlinarith
  have a1 : SC.angleAt 1 = Real.pi / 3 := by
    apply angleAt_of_cos SC 1 _ (by positivity) (by linarith)
    rw [Erdos634.Draft.G3CAng.cos_angleAt_opp SC 1 (by rw [show (1 : Fin 3) + 1 = 2 from rfl, o2]; norm_num)
      (by rw [show (1 : Fin 3) + 2 = 0 from rfl, o0]; norm_num)]
    simp only [show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, o1, o2, o0]
    rw [Real.cos_pi_div_three]; nlinarith
  have hs := SC.angleAt_sum
  simp at hs
  have a2 : SC.angleAt 2 = Real.pi / 6 := by linarith
  have hrat : RatAngles SC := by
    intro k
    fin_cases k
    · exact ⟨1 / 2, by simp [a0]; ring⟩
    · exact ⟨1 / 3, by simp [a1]; ring⟩
    · exact ⟨1 / 6, by simp [a2]; ring⟩
  have hneq : ¬ EquilSides SC := by
    intro h
    have := (equilSides_iff_angles _).mp h 0
    rw [a0] at this; linarith
  have hni : ¬ IsoSides SC := by
    rintro ⟨v, hv⟩
    have hb := (iso_sides_iff_angles SC v).mp hv
    fin_cases v <;> simp at hb <;> linarith
  exact ⟨⟨hrat, hneq, hni⟩, (thm53_verbatim _ hrat hneq).2.2.1 (Or.inl hni)⟩

end Erdos634.Laczkovich9

#print axioms Erdos634.Laczkovich9.wit_c2
#print axioms Erdos634.Laczkovich9.wit_right_iso
#print axioms Erdos634.Laczkovich9.wit_scalene
