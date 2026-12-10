import Mathlib
import Erdos634.Draft.Wk67B

/-!
# Wk67C: the cases (i)-(iv), (vi) of Theorem 2.1 give the conditions (i)-(iii) of Theorem 3.1 (DCG 48 (2012), proof of "only if", p. 336-337)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, Thm 3.1: "Therefore, A must satisfy one of the conditions of (i)-(iv) and (vi) of Theorem 2.1.
It is clear that in each case, one of (i)-(iii) of Theorem 3.1 holds."), Beeson, Beeson-Zhang (framework `Thm21Def`).

LEAN (`class_cond`): for `C : CongruentRegionDissection N`, `P : ConvPoly M`, `Concl1 C P` gives `IsPara P`, `Concl4 C P` gives `RegTri P`, and `Concl2 C P`, `Concl3 C P`, `Concl6 C P` give
`Cond3 P` (`cos delta` rational: `Laczkovich9.cos_gamma_rat` from the commensurable sines for (ii), (iii); `cos (2 pi/3) = -1/2` for (vi), where `m = n = 2`).
-/

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal.RG Erdos634.TilePlacement
  Erdos634.Laczkovich9z6 Erdos634.Draft.LaczFormal4

namespace Erdos634.Draft.Wk67

theorem angle_sum3 {N : ℕ} (C : CongruentRegionDissection N) :
    angleAt C.model 0 + angleAt C.model 1 + angleAt C.model 2 = Real.pi :=
  Erdos634.Draft.LaczFormal.angleAt_sum C.model

theorem cos_gamma_of_sinComm {N : ℕ} (C : CongruentRegionDissection N) (h : SinComm C) :
    ∃ r : ℚ, Real.cos (angleAt C.model 2) = r := by
  have p0 : 0 < angleAt C.model 0 := Erdos634.MarchFlank.cornerAngle_pos C.model 0
  have p1 : 0 < angleAt C.model 1 := Erdos634.MarchFlank.cornerAngle_pos C.model 1
  have p2 : 0 < angleAt C.model 2 := Erdos634.MarchFlank.cornerAngle_pos C.model 2
  exact Erdos634.Laczkovich9.cos_gamma_rat _ _ _ p0 p1 p2 (angle_sum3 C) h.2.1 h.2.2

theorem cond3_of_concl2 {N M : ℕ} [NeZero M] (C : CongruentRegionDissection N) (P : ConvPoly M) (h : Concl2 C P) : Cond3 P := by
  obtain ⟨hrat, ⟨i, j, hij, hk, m, n, hi, hj⟩, hsin⟩ := h
  have hs := angle_sum3 C
  refine ⟨hrat, angleAt C.model 2, cos_gamma_of_sinComm C hsin, i, j, hij, hk, m, n, ?_, ?_⟩
  · rw [hi]; congr 1; linarith
  · rw [hj]; congr 1; linarith

theorem cond3_of_concl3 {N M : ℕ} [NeZero M] (C : CongruentRegionDissection N) (P : ConvPoly M) (h : Concl3 C P) : Cond3 P := by
  obtain ⟨hrat, ⟨i, j, hij, hk, m, n, hi, hj⟩, hsin⟩ := h
  have hs := angle_sum3 C
  obtain ⟨r, hr⟩ := cos_gamma_of_sinComm C hsin
  refine ⟨hrat, angleAt C.model 0 + angleAt C.model 1, ⟨-r, ?_⟩, i, j, hij, hk, m, n, ?_, ?_⟩
  · have : angleAt C.model 0 + angleAt C.model 1 = Real.pi - angleAt C.model 2 := by linarith
    rw [this, Real.cos_pi_sub, hr]; push_cast; ring
  · rw [hi]; congr 1; linarith
  · rw [hj]; congr 1; linarith

theorem cos_two_pi_three : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]

theorem cond3_of_concl6 {N M : ℕ} [NeZero M] (C : CongruentRegionDissection N) (P : ConvPoly M) (h : Concl6 C P) : Cond3 P := by
  obtain ⟨hM, hrat, -, hang, -, -⟩ := h
  subst hM
  refine ⟨hrat, 2 * Real.pi / 3, ⟨-(1 / 2 : ℚ), ?_⟩, 0, 1, by decide, fun k _ _ => hang k, 2, 2, ?_, ?_⟩
  · rw [cos_two_pi_three]; push_cast; ring
  · rw [hang 0]; push_cast; ring
  · rw [hang 1]; push_cast; ring

/-- cases (i), (ii), (iii), (iv), (vi) of Theorem 2.1 give (i), (ii), (iii) of Theorem 3.1 -/
theorem class_cond {N M : ℕ} [NeZero M] (C : CongruentRegionDissection N) (P : ConvPoly M)
    (h : Concl1 C P ∨ Concl2 C P ∨ Concl3 C P ∨ Concl4 C P ∨ Concl6 C P) : RegTri P ∨ IsPara P ∨ Cond3 P := by
  rcases h with h | h | h | h | h
  · exact Or.inr (Or.inl ⟨h.1.1, h.1.2⟩)
  · exact Or.inr (Or.inr (cond3_of_concl2 C P h))
  · exact Or.inr (Or.inr (cond3_of_concl3 C P h))
  · exact Or.inl ⟨h.1, h.2.1⟩
  · exact Or.inr (Or.inr (cond3_of_concl6 C P h))

#print axioms Erdos634.Draft.Wk67.cond3_of_concl2
#print axioms Erdos634.Draft.Wk67.cond3_of_concl3
#print axioms Erdos634.Draft.Wk67.cond3_of_concl6
#print axioms Erdos634.Draft.Wk67.class_cond

end Erdos634.Draft.Wk67
