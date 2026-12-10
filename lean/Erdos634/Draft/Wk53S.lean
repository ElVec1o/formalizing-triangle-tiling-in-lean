import Erdos634.Draft.Wk53R

/-!
# Wk53S: non-vacuity witness and sharpness controls for DCG 19 Lemma 8

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 8.
Witness: the regular hexagon of side `2` (vertices `(2,0), (1,s), (-1,s), (-2,0), (-1,-s), (1,-s)`, `s = sqrt 3`), `delta = pi/3`, `gamma = 2 pi/3` (`gamma + delta = pi`, `gamma != pi/2`),
every interior angle `2 pi/3`, labels `(p, r) = (2,0)` at the vertices `0, 3` (angle `2 delta`, UNDESIRABLE, `r < p`) and `(0,1)` at the others (angle `gamma`); `sum p = sum r = 4`, `mu = 4`.
* `hexG : PolyG (2 pi/3) (pi/3)`, `hexG_undes` (the hypothesis of `DelStep` is satisfied), `hexG_mu : mu = 4`, `hexG_step` (the step of the print produces a successor with `mu < 4`), `hexG_lemma8` (the conclusion).
* Controls: `ray_cone_sharp_delta` (at `alpha = delta` the strict inequality of `ray_cone` fails), `ray_cone_sharp_two_pi` (at `alpha = 2 pi` it fails), so both hypotheses of the cone lemma are needed.
-/

namespace Erdos634.Draft.Wk53

open scoped Classical RealInnerProductSpace
open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk49
open Erdos634.CertCoord (mkPt mkPt_zero mkPt_one)
open Erdos634.Draft.Wk25Shoe (shoe cc)
open Erdos634.Draft.Wk38 (TrapDec)

noncomputable def s3 : ℝ := Real.sqrt 3
theorem s3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
theorem s3_pos : 0 < s3 := Real.sqrt_pos.mpr (by norm_num)

noncomputable def hexW : Fin 6 → Plane :=
  ![mkPt 2 0, mkPt 1 s3, mkPt (-1) s3, mkPt (-2) 0, mkPt (-1) (-s3), mkPt 1 (-s3)]

noncomputable def hexC : ConvPoly 6 where
  v := hexW
  three_le := by norm_num
  left := by
    have hs := s3_pos
    intro i j h1 h2
    fin_cases i <;> fin_cases j <;> simp [hexW, cross2] at h1 h2 ⊢ <;> nlinarith [s3_pos]

noncomputable def hexP : SimpleLoop 6 := Erdos634.Draft.Wk45A.convLoop hexC

theorem hexP_v : hexP.v = hexW := rfl

theorem hex_shoe : 0 < shoe hexP.v := Erdos634.Draft.Wk45A.shoe_pos hexC

theorem hex_corner (j : Fin 6) : intAngle hexP.v j = 2 * Real.pi / 3 := by
  have hs := s3_pos
  have h2 := s3_sq
  have hc : Real.cos (Real.pi - 2 * Real.pi / 3) = 1 / 2 := by
    rw [show Real.pi - 2 * Real.pi / 3 = Real.pi / 3 by ring]; exact Real.cos_pi_div_three
  have hsn : Real.sin (Real.pi - 2 * Real.pi / 3) = s3 / 2 := by
    rw [show Real.pi - 2 * Real.pi / 3 = Real.pi / 3 by ring]; exact Real.sin_pi_div_three
  have hpi := Real.pi_pos
  rw [intAngle_eq, hexP_v]
  fin_cases j <;>
  · simp only [Fin.reduceSub, Fin.reduceAdd]
    refine corner_eval _ _ _ 2 2 (by norm_num) (by norm_num) ?_ ?_ (2 * Real.pi / 3) (by linarith) (by linarith) ?_ ?_
    · simp [hexW]; nlinarith
    · simp [hexW]; nlinarith
    · rw [hc]; simp [hexW]; nlinarith
    · rw [hsn]; simp [hexW]; nlinarith

/-- labels: `(2,0)` at the vertices `0` and `3`, `(0,1)` elsewhere -/
def hexp : Fin 6 → ℕ := ![2, 0, 0, 2, 0, 0]
def hexr : Fin 6 → ℕ := ![0, 1, 1, 0, 1, 1]

noncomputable def hexG : PolyG (2 * Real.pi / 3) (Real.pi / 3) where
  N := 6
  inst := inferInstance
  P := hexP
  ccw := hex_shoe
  p := hexp
  r := hexr
  ang := fun j => by
    rw [hex_corner]
    fin_cases j <;> simp [hexp, hexr] <;> ring
  pne := fun j => by fin_cases j <;> simp [hexp, hexr]
  bal := by simp [Fin.sum_univ_six, hexp, hexr]

theorem hexG_undes : ∃ j, ¬ Des (hexG.p j) (hexG.r j) ∧ hexG.r j < hexG.p j :=
  ⟨0, by unfold Des; simp [hexG, hexp, hexr], by simp [hexG, hexp, hexr]⟩

theorem hexG_mu : hexG.mu = 4 := by
  unfold PolyG.mu
  change (∑ j : Fin 6, if Des (hexp j) (hexr j) then 0 else hexp j + hexr j) = 4
  rw [Fin.sum_univ_six]
  simp [hexp, hexr, Des]

theorem hexG_ok : 0 < 2 * Real.pi / 3 ∧ 0 < Real.pi / 3 ∧ 2 * Real.pi / 3 + Real.pi / 3 = Real.pi ∧ 2 * Real.pi / 3 ≠ Real.pi / 2 := by
  have hpi := Real.pi_pos
  refine ⟨by positivity, by positivity, by ring, ?_⟩
  intro h; linarith

/-- the step of the print on the witness: a successor with smaller `mu` exists -/
theorem hexG_step : ∃ A' : PolyG (2 * Real.pi / 3) (Real.pi / 3), A'.mu < hexG.mu ∧
    ((∃ k, TrapDec (2 * Real.pi / 3) (Real.pi / 3) (loopRegion A'.P) k) →
      ∃ k, TrapDec (2 * Real.pi / 3) (Real.pi / 3) (loopRegion hexG.P) k) :=
  delStep _ _ hexG_ok.1 hexG_ok.2.1 hexG_ok.2.2.1 hexG_ok.2.2.2 hexG hexG_undes

theorem hexG_lemma8 : ∃ k, TrapDec (2 * Real.pi / 3) (Real.pi / 3) (loopRegion hexG.P) k :=
  lemma8 _ _ hexG_ok.1 hexG_ok.2.1 hexG_ok.2.2.1 hexG_ok.2.2.2 hexG

/-! ### sharpness of the cone lemma -/

theorem ray_cone_sharp_delta (δ : ℝ) : ¬ (Real.cos δ * Real.sin δ - Real.sin δ * Real.cos δ < 0) := by
  intro h; linarith

theorem ray_cone_sharp_two_pi {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < Real.pi) :
    ¬ (Real.cos (2 * Real.pi) * Real.sin δ - Real.sin (2 * Real.pi) * Real.cos δ < 0) := by
  have h := Real.sin_pos_of_pos_of_lt_pi hδ0 hδ1
  simp only [Real.cos_two_pi, Real.sin_two_pi]
  intro hh; linarith

end Erdos634.Draft.Wk53
