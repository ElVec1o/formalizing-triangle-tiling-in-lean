-- Draft/LaczFormalDM140W2.lean -- Laczkovich (Discrete Math. 140 (1995)) Thm 5.1, equations (5),(6): a REAL multi-tile witness for `T51i2.conjTile_geo`.
--   Dissection: `W1.D3` (3 tiles, 30-60-90, three scales) of the side-6 equilateral triangle `EqT`; n = 6, model angles pi*(2,3,1)/6 (labels 0,1,2 = pi/3, pi/2, pi/6).
--   Labels a = 0 (pi/3), b = 2 (pi/6), l = 1 (pi/2): the three corners of `EqT` contain NO pi/2 tile angle (hzero holds, proved from the corner counts `scnt`).
--   Rz = the count vectors of the two non-corner tile vertices M = (3,0) and F = (21/4, 3 sqrt 3/4).  Every hypothesis of `conjTile_geo` is discharged; no hypothesis is assumed.
-- NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 5.1), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDM140W1
import Erdos634.Draft.LaczFormalDM140T51i2

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.CertCoord Erdos634.Draft.LaczFormal.RG Erdos634.Draft.LaczFormal.T51j4
open Erdos634.Draft.LaczFormal.W1
open Erdos634.Laczkovich.L1990H (modelAngles)
open Erdos634.Laczkovich.L23W (cotFieldS)
open Erdos634.Draft.LaczFormal4.T51d (ConjTile cj)

namespace Erdos634.Draft.LaczFormal.W2

theorem mkPt_inj' (a b c d : ℝ) : mkPt a b = mkPt c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have h0 := congrArg (fun p : Plane => p 0) h
    have h1 := congrArg (fun p : Plane => p 1) h
    simp only [mkPt_zero, mkPt_one] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- The model-type labelling of the tile corners: tile 0 identity, tile 1 `swap 1 2`, tile 2 `swap 0 2`. -/
noncomputable def idx : Fin 3 → Equiv.Perm (Fin 3) := ![Equiv.refl _, Equiv.swap 1 2, Equiv.swap 0 2]

theorem hidx : ∀ (i : Fin 3) (v : Fin 3), D3.model.angleAt (idx i v) = (D3.tile i).angleAt v := by
  intro i v
  fin_cases i <;> fin_cases v <;>
    simp [D3, idx, aA0, aA1, aA2, aX0, aX1, aX2, aY0, aY1, aY2, Equiv.swap_apply_def]

theorem hrt_mem : rt ∈ cotFieldS (modelAngles D3.model) := by
  have h6 : Real.pi / 6 ∈ modelAngles D3.model := ⟨2, aA2.symm⟩
  have hl : Erdos634.Laczkovich.L1990A.lcot (Real.pi / 6) = rt := by
    unfold Erdos634.Laczkovich.L1990A.lcot
    rw [Real.cos_pi_div_six, Real.sin_pi_div_six]
    show Real.sqrt 3 / 2 / (1 / 2) = Real.sqrt 3
    ring
  exact Subfield.subset_closure ⟨_, h6, hl⟩

theorem hTF : ∀ (k : Fin 3) (v : Fin 2), EqT.pts k v ∈ cotFieldS (modelAngles D3.model) := by
  have hr := hrt_mem
  intro k v
  have h1 : ((1 : ℝ)) ∈ cotFieldS (modelAngles D3.model) := Subfield.one_mem _
  have h3 : ((3 : ℝ)) ∈ cotFieldS (modelAngles D3.model) := by
    rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num]; exact add_mem (add_mem h1 h1) h1
  have h6 : ((6 : ℝ)) ∈ cotFieldS (modelAngles D3.model) := by
    rw [show (6 : ℝ) = 3 + 3 by norm_num]; exact add_mem h3 h3
  have h0 : ((0 : ℝ)) ∈ cotFieldS (modelAngles D3.model) := Subfield.zero_mem _
  have h3r : 3 * rt ∈ cotFieldS (modelAngles D3.model) := Subfield.mul_mem _ h3 hr
  fin_cases k <;> fin_cases v <;> simp [EqT, mkPt_zero, mkPt_one] <;> assumption

noncomputable def cc : Fin 3 → Fin 3 → ℕ := fun i l => scnt D3 idx (EqT.pts i) l

theorem hzero : ∀ i, cc i 1 = 0 := by
  have hr := rt_pos
  intro i
  unfold cc scnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨j, v⟩ _ ⟨h1, h2⟩
  fin_cases i <;> fin_cases j <;> fin_cases v <;>
    simp [D3, idx, TA, TX, TY, EqT, mkPt_inj', Equiv.swap_apply_def, hr.ne', Matrix.cons_val_zero] at h1 h2 <;>
    nlinarith

/-- Count vectors at the two non-corner tile vertices. -/
def Rz : (Fin 3 → ℕ) → Prop := fun x => x = (fun l => scnt D3 idx pM l) ∨ x = (fun l => scnt D3 idx pF l)

theorem hRz : ∀ x, Rz x → ∃ X, (∃ j k, (D3.tile j).pts k = X) ∧ (∀ j, X ≠ EqT.pts j) ∧ ∀ l, x l = scnt D3 idx X l := by
  have hr := rt_pos
  rintro x (rfl | rfl)
  · refine ⟨pM, ⟨0, 1, rfl⟩, fun j => ?_, fun l => rfl⟩
    fin_cases j <;> simp [EqT, mkPt_inj', hr.ne'] <;>
      first | exact hr.ne' | (intro h; norm_num at h) | (intro h; nlinarith)
  · refine ⟨pF, ⟨1, 2, rfl⟩, fun j => ?_, fun l => rfl⟩
    fin_cases j <;> simp [EqT, mkPt_inj', hr.ne'] <;>
      first | exact hr.ne' | (intro h; norm_num at h) | (intro h; nlinarith)

theorem hlt : ∀ l, 0 < (![2, 3, 1] : Fin 3 → ℕ) l ∧ (![2, 3, 1] : Fin 3 → ℕ) l < 6 := by
  intro l; fin_cases l <;> simp

theorem haA : ∀ l, D3.model.angleAt l = Real.pi * ((![2, 3, 1] : Fin 3 → ℕ) l : ℕ) / (6 : ℕ) := by
  intro l
  fin_cases l
  · show TA.angleAt 0 = _
    rw [aA0]; simp <;> ring
  · show TA.angleAt 1 = _
    rw [aA1]; simp <;> ring
  · show TA.angleAt 2 = _
    rw [aA2]; simp <;> ring

theorem hbase : (EqT.pts 1 - EqT.pts 0) 1 = 0 := by
  simp [EqT, mkPt_one]

theorem hup : EqT.pts 0 1 ≤ EqT.pts 2 1 := by
  have := rt_pos
  simp [EqT, mkPt_one]; linarith

/-- **Non-vacuity of `conjTile_geo` (Laczkovich Thm 5.1, eqs. (5), (6)) on a real 3-tile, 3-scale dissection of the equilateral triangle.**
All hypotheses are discharged: `hreg` by construction, `hTF` (coordinates in the cotangent field: `sqrt 3 = cot(pi/6)`), `hzero` (no pi/2 at a corner), `hRz` (the two
non-corner vertices), `hidxA`, `hc`. -/
theorem conjTile_witness :
    ConjTile 6 2 1 3 (∑ i, cc i 0) (∑ i, cc i 2) (fun w => ∃ x, Rz x ∧ w = (x 0, x 2, x 1)) :=
  Erdos634.Draft.LaczFormal.T51i2.conjTile_geo D3 (by norm_num) EqT rfl hbase hup hTF (n := 6) (by norm_num)
    ![2, 3, 1] hlt haA idx hidx cc (Equiv.refl _) (fun _ _ => rfl) 0 2 1 (by decide) (by decide) (by decide) hzero Rz hRz

end Erdos634.Draft.LaczFormal.W2

#print axioms Erdos634.Draft.LaczFormal.W2.conjTile_witness
