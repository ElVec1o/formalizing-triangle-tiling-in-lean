import Erdos634.Draft.Wk49D
import Erdos634.Draft.Wk48H
import Erdos634.Draft.LaczFormalDCG19Ear97

/-!
# Wk49E: non-vacuity witness for `Adm` and for Lemma 7 (a skew L-hexagon with a reflex vertex)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7;
the L-hexagon `hexLoop` is the corpus witness of `LaczFormalDCG19Ear97`.
Witness: `Lskew = skewL ∘ hexLoop`, `skewL (s, t) = (5 s + 3 t, 4 t)` (the shear sending the unit square to the rhombus with sides `(5,0)`, `(3,4)`), vertices
`(0,0), (10,0), (13,4), (8,4), (11,8), (6,8)`, `gamma = arccos (3/5)` (`cos gamma = 3/5`, `sin gamma = 4/5`), `delta = pi - gamma`.
Interior angles `gamma, delta, gamma, delta + pi (reflex), gamma, delta`; classes `0 1 0 1 0 1` (alternating), 3 vertices of class 0 (`half`).
* `Lskew_adm`: `Adm gamma delta Lskew` (counterclockwise, every angle in the four values, half).
* `lskew_polyA`: the `PolyA`; `cycE cl = 0`; `lskew_trapDec`: the conclusion of Lemma 7 for it, from `Wk49D.base_hyp`.
-/

namespace Erdos634.Draft.Wk49

open scoped Classical RealInnerProductSpace
open Erdos634.Geometry Erdos634.Draft.Wk48 Erdos634.Draft.Wk48B Erdos634.Draft.Wk38 Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E
open Erdos634.CertCoord (mkPt mkPt_zero mkPt_one)
open Erdos634.Draft.Wk25Shoe (shoe cc)

/-! ### images of simple loops under injective linear maps -/

noncomputable def mapLoop {n : ℕ} [NeZero n] (T : Plane →ₗ[ℝ] Plane) (hT : Function.Injective T) (P : SimpleLoop n) :
    SimpleLoop n where
  v := fun i => T (P.v i)
  three_le := P.three_le
  nonadj := by
    intro i j h1 h2 h3
    have := P.nonadj i j h1 h2 h3
    have hseg : ∀ a b, T '' segment ℝ a b = segment ℝ (T a) (T b) := fun a b => by
      simpa using image_segment ℝ T.toAffineMap a b
    rw [← hseg, ← hseg]
    exact (Set.disjoint_image_iff hT).2 this
  adj := by
    intro i
    have hseg : ∀ a b, T '' segment ℝ a b = segment ℝ (T a) (T b) := fun a b => by
      simpa using image_segment ℝ T.toAffineMap a b
    rw [← hseg, ← hseg, ← Set.image_inter hT, P.adj i, Set.image_singleton]

/-- the shear `(s, t) ↦ (5 s + 3 t, 4 t)` -/
noncomputable def skewL : Plane →ₗ[ℝ] Plane where
  toFun z := mkPt (5 * z 0 + 3 * z 1) (4 * z 1)
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring

theorem skewL_apply0 (z : Plane) : skewL z 0 = 5 * z 0 + 3 * z 1 := by simp [skewL]
theorem skewL_apply1 (z : Plane) : skewL z 1 = 4 * z 1 := by simp [skewL]

theorem skewL_inj : Function.Injective skewL := by
  intro x y h
  have h0 := congrArg (fun z : Plane => z 0) h
  have h1 := congrArg (fun z : Plane => z 1) h
  simp only [skewL_apply0, skewL_apply1] at h0 h1
  ext i
  fin_cases i
  · simp; linarith
  · simp; linarith

noncomputable def Lskew : SimpleLoop 6 := mapLoop skewL skewL_inj hexLoop

/-- the vertices of the witness -/
noncomputable def wL : Fin 6 → Plane :=
  ![mkPt 0 0, mkPt 10 0, mkPt 13 4, mkPt 8 4, mkPt 11 8, mkPt 6 8]

theorem Lskew_v (j : Fin 6) : Lskew.v j = wL j := by
  show skewL (hexV j) = wL j
  ext i
  fin_cases j <;> fin_cases i <;> simp [skewL_apply0, skewL_apply1, hexV, wL] <;> norm_num

/-! ### evaluation of an interior angle from coordinates -/

theorem norm_eq_of_sq (x : Plane) (n : ℝ) (hn : 0 ≤ n) (h : x 0 ^ 2 + x 1 ^ 2 = n ^ 2) : ‖x‖ = n := by
  have : ‖x‖ ^ 2 = n ^ 2 := by rw [norm_sq_eq]; exact h
  exact (sq_eq_sq₀ (norm_nonneg _) hn).1 this

theorem corner_eval (p V q : Plane) (na nb : ℝ) (hna : 0 < na) (hnb : 0 < nb)
    (ha : (V 0 - p 0) ^ 2 + (V 1 - p 1) ^ 2 = na ^ 2) (hb : (q 0 - V 0) ^ 2 + (q 1 - V 1) ^ 2 = nb ^ 2)
    (α : ℝ) (h0 : 0 < α) (h1 : α < 2 * Real.pi)
    (hc : Real.cos (Real.pi - α) = ((V 0 - p 0) * (q 0 - V 0) + (V 1 - p 1) * (q 1 - V 1)) / (na * nb))
    (hs : Real.sin (Real.pi - α) = ((V 0 - p 0) * (q 1 - V 1) - (V 1 - p 1) * (q 0 - V 0)) / (na * nb)) :
    intAngle3 p V q = α := by
  have hp : p ≠ V := by
    rintro rfl
    simp at ha
    nlinarith
  have hq : q ≠ V := by
    rintro rfl
    simp at hb
    nlinarith
  have n1 : ‖V - p‖ = na := norm_eq_of_sq _ _ hna.le (by simpa using ha)
  have n2 : ‖q - V‖ = nb := norm_eq_of_sq _ _ hnb.le (by simpa using hb)
  apply intAngle3_eq_of_cos_sin p V q hp hq α h0 h1
  · rw [hc, n1, n2, inner_eq]; simp
  · rw [hs, n1, n2]; simp [crs]

/-! ### the angle `gamma` -/

noncomputable def gL : ℝ := Real.arccos (3 / 5)
noncomputable def dL : ℝ := Real.pi - gL

theorem cos_gL : Real.cos gL = 3 / 5 := Real.cos_arccos (by norm_num) (by norm_num)

theorem gL_pos : 0 < gL := by
  unfold gL
  apply Real.arccos_pos.2; norm_num

theorem gL_lt : gL < Real.pi / 2 := by
  unfold gL
  rw [Real.arccos_lt_pi_div_two]; norm_num

theorem sin_gL : Real.sin gL = 4 / 5 := by
  have h := Real.sin_sq_add_cos_sq gL
  rw [cos_gL] at h
  have hp : 0 < Real.sin gL := Real.sin_pos_of_pos_of_lt_pi gL_pos (by linarith [gL_lt, Real.pi_pos])
  nlinarith

theorem std_L : Std gL dL := by
  refine ⟨gL_pos, ?_, by unfold dL; ring, ?_⟩
  · unfold dL; linarith [gL_lt, Real.pi_pos]
  · exact ne_of_lt gL_lt

theorem cos_dL : Real.cos dL = -(3 / 5) := by unfold dL; rw [Real.cos_pi_sub, cos_gL]
theorem sin_dL : Real.sin dL = 4 / 5 := by unfold dL; rw [Real.sin_pi_sub, sin_gL]

theorem ang_g (n : ℝ) (hn : n = 3 / 5) : Real.cos (Real.pi - gL) = -n ∧ Real.sin (Real.pi - gL) = 4 / 5 := by
  rw [Real.cos_pi_sub, Real.sin_pi_sub, cos_gL, sin_gL, hn]; exact ⟨rfl, rfl⟩

theorem ang_d : Real.cos (Real.pi - dL) = 3 / 5 ∧ Real.sin (Real.pi - dL) = 4 / 5 := by
  have : Real.pi - dL = gL := by unfold dL; ring
  rw [this, cos_gL, sin_gL]; exact ⟨rfl, rfl⟩

theorem ang_dp : Real.cos (Real.pi - (dL + Real.pi)) = -(3 / 5) ∧ Real.sin (Real.pi - (dL + Real.pi)) = -(4 / 5) := by
  have : Real.pi - (dL + Real.pi) = -dL := by ring
  rw [this, Real.cos_neg, Real.sin_neg, cos_dL, sin_dL]; exact ⟨rfl, rfl⟩

theorem dL_gt : Real.pi / 2 < dL := by unfold dL; linarith [gL_lt]
theorem dL_lt : dL < Real.pi := by unfold dL; linarith [gL_pos]

theorem cg : Real.cos (Real.pi - gL) = -(3 / 5) := by rw [Real.cos_pi_sub, cos_gL]
theorem sg : Real.sin (Real.pi - gL) = 4 / 5 := by rw [Real.sin_pi_sub, sin_gL]
theorem cd : Real.cos (Real.pi - dL) = 3 / 5 := ang_d.1
theorem sd : Real.sin (Real.pi - dL) = 4 / 5 := ang_d.2
theorem cdp : Real.cos (Real.pi - (dL + Real.pi)) = -(3 / 5) := ang_dp.1
theorem sdp : Real.sin (Real.pi - (dL + Real.pi)) = -(4 / 5) := ang_dp.2

theorem ang0 : intAngle Lskew.v 0 = gL := by
  rw [intAngle_eq]
  simp only [Fin.reduceSub, Fin.reduceAdd, Lskew_v]
  exact corner_eval _ _ _ 10 10 (by norm_num) (by norm_num) (by simp [wL] <;> norm_num) (by simp [wL] <;> norm_num)
    gL gL_pos (by linarith [gL_lt, Real.pi_pos]) (by rw [cg]; simp [wL] <;> norm_num) (by rw [sg]; simp [wL] <;> norm_num)

theorem ang1 : intAngle Lskew.v 1 = dL := by
  rw [intAngle_eq]
  simp only [Fin.reduceSub, Fin.reduceAdd, Lskew_v]
  exact corner_eval _ _ _ 10 5 (by norm_num) (by norm_num) (by simp [wL] <;> norm_num) (by simp [wL] <;> norm_num)
    dL (by linarith [dL_gt, Real.pi_pos]) (by linarith [dL_lt, Real.pi_pos]) (by rw [cd]; simp [wL] <;> norm_num) (by rw [sd]; simp [wL] <;> norm_num)

theorem ang2 : intAngle Lskew.v 2 = gL := by
  rw [intAngle_eq]
  simp only [Fin.reduceSub, Fin.reduceAdd, Lskew_v]
  exact corner_eval _ _ _ 5 5 (by norm_num) (by norm_num) (by simp [wL] <;> norm_num) (by simp [wL] <;> norm_num)
    gL gL_pos (by linarith [gL_lt, Real.pi_pos]) (by rw [cg]; simp [wL] <;> norm_num) (by rw [sg]; simp [wL] <;> norm_num)

theorem ang3 : intAngle Lskew.v 3 = dL + Real.pi := by
  rw [intAngle_eq]
  simp only [Fin.reduceSub, Fin.reduceAdd, Lskew_v]
  exact corner_eval _ _ _ 5 5 (by norm_num) (by norm_num) (by simp [wL] <;> norm_num) (by simp [wL] <;> norm_num)
    (dL + Real.pi) (by linarith [dL_gt, Real.pi_pos]) (by linarith [dL_lt, Real.pi_pos])
    (by rw [cdp]; simp [wL] <;> norm_num) (by rw [sdp]; simp [wL] <;> norm_num)

theorem ang4 : intAngle Lskew.v 4 = gL := by
  rw [intAngle_eq]
  simp only [Fin.reduceSub, Fin.reduceAdd, Lskew_v]
  exact corner_eval _ _ _ 5 5 (by norm_num) (by norm_num) (by simp [wL] <;> norm_num) (by simp [wL] <;> norm_num)
    gL gL_pos (by linarith [gL_lt, Real.pi_pos]) (by rw [cg]; simp [wL] <;> norm_num) (by rw [sg]; simp [wL] <;> norm_num)

theorem ang5 : intAngle Lskew.v 5 = dL := by
  rw [intAngle_eq]
  simp only [Fin.reduceSub, Fin.reduceAdd, Lskew_v]
  exact corner_eval _ _ _ 5 10 (by norm_num) (by norm_num) (by simp [wL] <;> norm_num) (by simp [wL] <;> norm_num)
    dL (by linarith [dL_gt, Real.pi_pos]) (by linarith [dL_lt, Real.pi_pos]) (by rw [cd]; simp [wL] <;> norm_num) (by rw [sd]; simp [wL] <;> norm_num)

theorem cls_g {j : Fin 6} (h : intAngle Lskew.v j = gL) : cls dL Lskew.v j = false := by
  unfold cls
  rw [h]
  simp only [decide_eq_false_iff_not, not_or]
  constructor <;> intro hh <;> linarith [gL_lt, dL_gt, Real.pi_pos]

theorem cls_d {j : Fin 6} (h : intAngle Lskew.v j = dL) : cls dL Lskew.v j = true := by
  unfold cls; rw [h]; simp

theorem cls_dp {j : Fin 6} (h : intAngle Lskew.v j = dL + Real.pi) : cls dL Lskew.v j = true := by
  unfold cls; rw [h]; simp

theorem cls_Lfun : cls dL Lskew.v = ![false, true, false, true, false, true] := by
  funext j
  fin_cases j
  · exact cls_g ang0
  · exact cls_d ang1
  · exact cls_g ang2
  · exact cls_dp ang3
  · exact cls_g ang4
  · exact cls_d ang5

theorem shoe_L : shoe Lskew.v = 120 := by
  unfold shoe
  rw [Fin.sum_univ_six]
  simp only [Fin.reduceAdd, Lskew_v]
  simp [cc, wL]
  norm_num

theorem Lskew_adm : Adm gL dL Lskew where
  ccw := by rw [shoe_L]; norm_num
  ang := by
    intro j
    fin_cases j
    · exact Or.inl ang0
    · exact Or.inr (Or.inr (Or.inl ang1))
    · exact Or.inl ang2
    · exact Or.inr (Or.inr (Or.inr ang3))
    · exact Or.inl ang4
    · exact Or.inr (Or.inr (Or.inl ang5))
  half := by
    rw [cls_Lfun]
    decide

/-- the witness polygon of Lemma 7 -/
noncomputable def lskewA : PolyA gL dL := ⟨6, inferInstance, Lskew, Lskew_adm⟩

theorem lskew_cl : lskewA.cl = [false, true, false, true, false, true] := by
  unfold PolyA.cl lskewA
  simp only
  rw [cls_Lfun]
  simp [List.ofFn_succ]

theorem lskew_cycE : cycE lskewA.cl = 0 := by
  rw [lskew_cl]; decide

/-- Lemma 7 for the witness: the region of the skew L-hexagon is decomposed into trapezoids (via the base case). -/
theorem lskew_trapDec : ∃ k, TrapDec gL dL (loopRegion Lskew) k :=
  base_hyp gL_pos std_L.2.1 std_L.2.2.1 lskewA lskew_cycE

end Erdos634.Draft.Wk49
