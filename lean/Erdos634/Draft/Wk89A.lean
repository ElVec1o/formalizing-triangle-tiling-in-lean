import Erdos634.Draft.Wk59D

/-!
# Wk89A (closing task T2): a witness for `thm21_exist_v_both` with `q ≠ 1`

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (DCG 48 (2012) 330-372, Thm 2.1 (v)).

`oct3`: the equiangular (all angles `3 pi / 4`), centrally symmetric octagon with sides `4,2,1,1,4,2,1,1`.  With `k = 4`, `q = 1/2`, `alpha = arctan (h / (2 - h))` (`h = sqrt 2 / 2`),
`beta = 3 pi / 4 - alpha`, `gamma = pi / 4`: `sin alpha / sin beta = 1/2`, `a = (4,2,1)` is a geometric progression of ratio `q`, and `a_4 = 1 > q^3 a_1 = 1/2` (parallelogram branch).
`alpha ≠ beta` is proved (`alpha_ne_beta`); control `oct3_not_q_one`: the same reading violates the progression hypothesis for `q = 1`.
-/

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.CertCoord Erdos634.TilePlacement
open Erdos634.Draft.LaczFormal.IsoWit (hh hh_pos hh_sq)
open Erdos634.Draft.Wk59 (dist_of_sq angle_135)

namespace Erdos634.Draft.Wk89

noncomputable def ox : Fin 8 → ℝ := ![0, 4, 4 + 2 * hh, 4 + 2 * hh, 4 + hh, hh, -hh, -hh]
noncomputable def oy : Fin 8 → ℝ := ![0, 0, 2 * hh, 1 + 2 * hh, 1 + 3 * hh, 1 + 3 * hh, 1 + hh, hh]
noncomputable def sv : Fin 8 → ℝ := ![4, 2, 1, 1, 4, 2, 1, 1]

theorem hh_lt_one : hh < 1 := by
  have := hh_pos; have := hh_sq; nlinarith

noncomputable def oct3 : ConvPoly 8 where
  v := fun k => mkPt (ox k) (oy k)
  three_le := by norm_num
  left := by
    intro i j hji hji1
    have := hh_pos; have := hh_sq; have := hh_lt_one
    fin_cases i <;> fin_cases j <;> first | (exfalso; revert hji hji1; decide) | (simp [cross2, mkPt, ox, oy] <;> nlinarith)

theorem oct3_side (i : Fin 8) : oct3.side i = sv i := by
  have := hh_pos; have := hh_sq
  unfold ConvPoly.side
  apply dist_of_sq
  · fin_cases i <;> simp [sv]
  · fin_cases i <;> simp [oct3, mkPt, ox, oy, sv] <;> nlinarith

theorem oct3_angle (i : Fin 8) : oct3.angle i = 3 * Real.pi / 4 := by
  have := hh_pos; have := hh_sq
  have h1 := oct3_side (i - 1)
  have h2 := oct3_side i
  have hs1 : 0 < sv (i - 1) := by fin_cases i <;> simp [sv]
  have hs2 : 0 < sv i := by fin_cases i <;> simp [sv]
  have hA : ‖oct3.v (i - 1) - oct3.v i‖ = sv (i - 1) := by
    rw [← dist_eq_norm, ← h1]; unfold ConvPoly.side; rw [sub_add_cancel]
  have hC : ‖oct3.v (i + 1) - oct3.v i‖ = sv i := by
    rw [← dist_eq_norm, dist_comm, ← h2]; rfl
  unfold ConvPoly.angle
  refine angle_135 _ _ _ _ _ hs1 hs2 hA hC ?_
  fin_cases i <;> simp [oct3, mkPt, ox, oy, sv] <;> nlinarith

theorem oct3_symm (i : Fin 8) : oct3.side i = oct3.side (i + Fin.ofNat 8 4) := by
  rw [oct3_side, oct3_side]; fin_cases i <;> simp [sv] <;> decide

theorem oct3_rat : RationalPoly oct3 := by
  intro i j
  rw [oct3_side, oct3_side]
  have h : ∀ i : Fin 8, ∃ n : ℕ, 0 < n ∧ sv i = n := by
    intro i
    fin_cases i
    · exact ⟨4, by norm_num, by simp [sv]⟩
    · exact ⟨2, by norm_num, by simp [sv]⟩
    · exact ⟨1, by norm_num, by simp [sv]⟩
    · exact ⟨1, by norm_num, by simp [sv]⟩
    · exact ⟨4, by norm_num, by simp [sv]⟩
    · exact ⟨2, by norm_num, by simp [sv]⟩
    · exact ⟨1, by norm_num, by simp [sv]⟩
    · exact ⟨1, by norm_num, by simp [sv]⟩
  obtain ⟨m, hm, em⟩ := h i
  obtain ⟨n, hn, en⟩ := h j
  exact ⟨n, m, hn, hm, by rw [em, en]; ring⟩

/-! ### the angles -/

noncomputable def al : ℝ := Real.arctan (hh / (2 - hh))
noncomputable def be : ℝ := 3 * Real.pi / 4 - al

theorem tan_pos' : 0 < hh / (2 - hh) := div_pos hh_pos (by linarith [hh_lt_one])

theorem al_pos : 0 < al := by
  unfold al
  rw [← Real.arctan_zero]
  exact Real.arctan_strictMono tan_pos'

theorem al_lt : al < Real.pi / 2 := Real.arctan_lt_pi_div_two _

theorem be_pos : 0 < be := by unfold be; linarith [al_lt, Real.pi_pos]

theorem sin_be : Real.sin be = hh * (Real.cos al + Real.sin al) := by
  unfold be
  have e : 3 * Real.pi / 4 - al = Real.pi - (Real.pi / 4 + al) := by ring
  rw [e, Real.sin_pi_sub, Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four]
  unfold hh; ring

theorem sin_al_rel : Real.sin al * (2 - hh) = hh * Real.cos al := by
  have hc : 0 < Real.cos al := Real.cos_arctan_pos _
  have ht : Real.tan al = hh / (2 - hh) := Real.tan_arctan _
  rw [Real.tan_eq_sin_div_cos] at ht
  have h2 : (2 - hh) ≠ 0 := by have := hh_lt_one; intro h; linarith
  rw [div_eq_div_iff hc.ne' h2] at ht
  exact ht

theorem sin_al_two : 2 * Real.sin al = Real.sin be := by
  rw [sin_be]; linear_combination sin_al_rel

theorem sin_be_pos : 0 < Real.sin be := by
  apply Real.sin_pos_of_pos_of_lt_pi be_pos
  unfold be; linarith [al_pos, Real.pi_pos]

theorem q_eq : (1 / 2 : ℝ) = Real.sin al / Real.sin be := by
  rw [eq_div_iff sin_be_pos.ne', ← sin_al_two]; ring

theorem alpha_ne_beta : al ≠ be := by
  intro h
  have h1 := sin_al_two
  have h2 := sin_be_pos
  rw [← h] at h1 h2
  linarith

theorem oct3_data : (∀ n : ℕ, n + 2 < 4 → oct3.side (0 + Fin.ofNat 8 (n + 1)) = (1 / 2) * oct3.side (0 + Fin.ofNat 8 n)) ∧
    (1 / 2 : ℝ) ^ (4 - 1) * oct3.side (0 + Fin.ofNat 8 0) < oct3.side (0 + Fin.ofNat 8 (4 - 1)) := by
  constructor
  · intro n hn
    have hn' : n < 2 := by omega
    interval_cases n <;> simp [oct3_side, sv, Fin.ofNat] <;> norm_num
  · simp [oct3_side, sv, Fin.ofNat] <;> norm_num

/-- **Witness for Theorem 2.1 (v) with `q = 1/2`** (`alpha ≠ beta`), parallelogram branch. -/
theorem thm21_exist_v_q_half :
    ∃ (N : ℕ) (T : PolyTiling N 8), T.P = oct3 ∧ RegularPQ T.C ∧
      angleAt T.C.model 0 = al ∧ angleAt T.C.model 1 = be ∧ angleAt T.C.model 2 = Real.pi / 4 ∧
      Concl5 T.C T.P ∧ al ≠ be ∧ (1 / 2 : ℝ) ^ (4 - 1) * oct3.side 0 < oct3.side 3 := by
  obtain ⟨N, T, h⟩ := Erdos634.Draft.Wk59.thm21_exist_v_both (M := 8) (k := 4) rfl le_rfl oct3 oct3_rat al be (Real.pi / 4)
    al_pos be_pos (by unfold be; ring) (fun i => by rw [oct3_angle]; unfold be; ring) oct3_symm (1 / 2) q_eq 0 false
    (fun n => oct3.side (0 + Fin.ofNat 8 n)) (fun n => by simp) oct3_data.1 oct3_data.2.le
  refine ⟨N, T, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, alpha_ne_beta, ?_⟩
  have := oct3_data.2
  simpa [Fin.ofNat] using this

/-- control: for `q = 1` the same reading violates the progression hypothesis. -/
theorem oct3_not_q_one : ¬ (oct3.side (0 + Fin.ofNat 8 1) = 1 * oct3.side (0 + Fin.ofNat 8 0)) := by
  simp [oct3_side, sv, Fin.ofNat] <;> norm_num

end Erdos634.Draft.Wk89

#print axioms Erdos634.Draft.Wk89.thm21_exist_v_q_half
#print axioms Erdos634.Draft.Wk89.oct3_not_q_one
