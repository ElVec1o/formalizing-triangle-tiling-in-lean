-- Draft/LaczFormalDM140W4.lean -- Laczkovich (Discrete Math. 140 (1995)) Thms 5.1/5.3: further non-vacuity witnesses on the multi-tile dissection `W1.D3`.
--   (1) `thm51_printed_D3`: `T51p.thm51_similar_printed` (the PRINTED Thm 5.1 output) instantiated on `D3` (3 tiles of three scales, non-equilateral model (pi/3,pi/2,pi/6),
--       region = the equilateral triangle `EqT`); the rationality hypothesis `hrat` is proved.
--   (2) `thm53_witness`: `T51i15.thm53_full` for the non-equilateral commensurable triangle `TA` (the 30-60-90 half): c(T) finite and <= 2.
--   (3) `case30_witness`: the hypotheses of `T51n.case30` (corner count (3,0), `ConjTile 3 1 1 1 3 0`) are jointly satisfiable, in the ARITHMETIC sense: model/target all pi/3, c = ![1,0,0] at every
--       corner, `ConjTile` proved directly (every k prime to 6 is 1 or 2 mod 3).  This is NOT geometric: a dissection of the equilateral triangle with a pi/3 tile angle at
--       each corner and tile model containing pi/3 needs, e.g., the 4-equilateral-tile cut, which is NOT built here (D3 has corner counts (2,0,2): the corner P2 carries two pi/6).
-- NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thms 5.1, 5.3), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDM140W1
import Erdos634.Draft.LaczFormalDM140T51p0
import Erdos634.Draft.LaczFormalDM140T51n
import Erdos634.Draft.LaczFormalDM140T51i15

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.CertCoord Erdos634.Draft.LaczFormal.RG Erdos634.Draft.LaczFormal.T51j4
open Erdos634.Draft.LaczFormal.W1
open Erdos634.Draft.LaczFormal4.T51d (ConjTile cj Out51x)

namespace Erdos634.Draft.LaczFormal.W4

theorem hrat3 : ∀ l, ∃ q : ℚ, D3.model.angleAt l = q * Real.pi := by
  intro l
  fin_cases l
  · exact ⟨1 / 3, by show TA.angleAt 0 = _; rw [aA0]; push_cast; ring⟩
  · exact ⟨1 / 2, by show TA.angleAt 1 = _; rw [aA1]; push_cast; ring⟩
  · exact ⟨1 / 6, by show TA.angleAt 2 = _; rw [aA2]; push_cast; ring⟩

/-- Thm 5.1 (printed output) on a real 3-tile, 3-scale dissection of the equilateral triangle. -/
theorem thm51_printed_D3 :
    ∃ σ ρ : Equiv.Perm (Fin 3), Erdos634.Draft.LaczFormal.T51p.Out51p (D3.model.angleAt (σ 0)) (D3.model.angleAt (σ 1))
      (D3.model.angleAt (σ 2)) (EqT.angleAt (ρ 0)) (EqT.angleAt (ρ 1)) (EqT.angleAt (ρ 2)) :=
  Erdos634.Draft.LaczFormal.T51p.thm51_similar_printed D3 EqT rfl hrat3

theorem commTA : Erdos634.Draft.LaczFormal.CommAngles TA := by
  rw [Erdos634.Draft.LaczFormal.commAngles_iff]
  intro k
  fin_cases k
  · exact ⟨1 / 3, by show TA.angleAt 0 = _; rw [aA0]; push_cast; ring⟩
  · exact ⟨1 / 2, by show TA.angleAt 1 = _; rw [aA1]; push_cast; ring⟩
  · exact ⟨1 / 6, by show TA.angleAt 2 = _; rw [aA2]; push_cast; ring⟩

/-- Thm 5.3 on the non-equilateral commensurable triangle `TA` (30-60-90). -/
theorem thm53_witness : (Erdos634.Laczkovich9.cSet TA).Finite ∧ Erdos634.Laczkovich9.cT TA ≤ 2 := by
  have hne : ∃ k, TA.angleAt k ≠ Real.pi / 3 := ⟨1, by rw [aA1]; intro h; linarith [Real.pi_pos]⟩
  have h := Erdos634.Draft.LaczFormal.T51i15.thm53_full TA commTA hne
  exact ⟨h.2.2.1, h.2.2.2.1⟩

theorem conjTile_333 : ConjTile 3 1 1 1 3 0 (fun _ => False) := by
  intro k hk
  have h3 : Nat.Coprime k 3 := Nat.Coprime.coprime_dvd_right (by norm_num : 3 ∣ 2 * 3) hk
  have hk3 : k % 3 ≠ 0 := by
    intro h
    have hd : 3 ∣ k := Nat.dvd_of_mod_eq_zero h
    have := Nat.gcd_eq_right hd
    rw [h3] at this
    omega
  have : k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases this with h | h
  · refine ⟨true, ?_⟩
    simp [cj, h]
  · refine ⟨false, ?_⟩
    simp [cj, h] <;> omega

/-- Arithmetic non-vacuity of `case30`. -/
theorem case30_witness :
    ∃ σ : Equiv.Perm (Fin 3), Out51x ((![Real.pi / 3, Real.pi / 3, Real.pi / 3] : Fin 3 → ℝ) (σ 0))
      ((![Real.pi / 3, Real.pi / 3, Real.pi / 3] : Fin 3 → ℝ) (σ 1)) ((![Real.pi / 3, Real.pi / 3, Real.pi / 3] : Fin 3 → ℝ) (σ 2))
      (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) := by
  have := Erdos634.Draft.LaczFormal4.T51d.case30 (n := 3) (by norm_num) ![Real.pi / 3, Real.pi / 3, Real.pi / 3]
    (fun _ => Real.pi / 3) ![![1, 0, 0], ![1, 0, 0], ![1, 0, 0]] ![1, 1, 1]
    (by intro l; fin_cases l <;> simp) 0 1 2 (by decide) (by decide) (by decide)
    (by intro i; fin_cases i <;> simp) (by intro i; fin_cases i <;> simp)
    (by intro i; fin_cases i <;> simp)
    (by simp; ring) (by intro l; fin_cases l <;> simp) (by simp)
    (by simp [Fin.sum_univ_three]) ⟨by simp [Fin.sum_univ_three], by simp [Fin.sum_univ_three]⟩
    (V := fun _ => False) (by simpa [Fin.sum_univ_three] using conjTile_333)
  simpa using this

end Erdos634.Draft.LaczFormal.W4

#print axioms Erdos634.Draft.LaczFormal.W4.thm51_printed_D3
#print axioms Erdos634.Draft.LaczFormal.W4.thm53_witness
#print axioms Erdos634.Draft.LaczFormal.W4.case30_witness
