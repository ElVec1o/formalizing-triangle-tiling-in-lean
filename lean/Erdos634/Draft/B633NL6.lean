import Mathlib
import Erdos634.Draft.B633NL4b
import Erdos634.Draft.B633NI
import Erdos634.Draft.LaczFormalL9Wit

/-!
# B633NL6: witness for alternative (2) of Theorem 3 of Beeson-Laczkovich-Zhang: a REAL non-reptile tiling with SQUARE `N` of a non-isosceles `T = (A, B, A/2 + B)`, `2 sin(A/4) = M/K`, `2K^2 - M^2` a square

NOTE, UNAUDITED.  Credit: Beeson-Laczkovich-Zhang (Thm 3 (2), Prop 29), Laczkovich (DM 140 Thm 2.4 as `LaczL35.thm24_printed`, via `B633NH.prop29_printed`), Beeson (1206.2229), Beeson-Rosu.
`(M, K) = (5, 25)`: `2 sin(A/4) = 1/5`, `2K^2 - M^2 = 1225 = 35^2`, so `A = 4 arcsin(1/10)`, `B = (pi - 3A/2)/2`, `C = A/2 + B`.  Prop 29 gives a tiling of `T` by the tile `(A/2, B, (pi + A/2)/2)` (Laczkovich Thm 2.4)
and says its number of tiles `n` is a square iff `2K^2 - M^2 = 1225` is; hence `n` is a square (here `n = 5 * 245^2`-type count is NOT computed; only that it is a square).  Non-reptile and non-isosceles are proved from `sin(A/4) = 1/10`
(an angle equality `A = B` would force `A/4 = pi/14` and `sin = 1/10 < 1/7 <= sin(pi/14)`, `A = C` would force `A/4 = pi/10`).
-/

open Real Erdos634.Geometry
open Erdos634.Draft.B633ND Erdos634.Draft.B633NH Erdos634.LaczL35 Erdos634.Draft.BeesonOther633A Erdos634.Draft.BeesonOther633B Erdos634.Draft.BeesonOther633C Erdos634.Draft.BeesonOther633F
  Erdos634.Draft.BeesonOther633G Erdos634.Draft.BeesonOther633I Erdos634.Draft.B633NC Erdos634.Draft.B633NF

namespace Erdos634.Draft.B633NL6

theorem glue2sq {T : Erdos634.Geometry.Tri} {A B C α β γ : ℝ}
    (hABC : [A, B, C].Perm [T.angleAt 0, T.angleAt 1, T.angleAt 2]) (hEx : Erdos634.LaczL35.PrintedConcl T α β γ)
    {s : ℤ} (hsq : IsSquare s) (hStd : ∀ (n : ℕ) (D : CongruentDissection n),
      [α, β, γ].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] →
      [A, B, C].Perm [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2] → (IsSquare n ↔ IsSquare s))
    (hnot : ¬ [A, B, C].Perm [α, β, γ]) :
    ∃ (n : ℕ) (D : CongruentDissection n), D.target = T ∧ IsSquare n ∧
      [α, β, γ].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] ∧
      ¬ [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] := by
  obtain ⟨Δ', h0, h1, h2, M, D, hc, hmod⟩ := hEx
  let D1 := retarget D T hc
  have hm : [α, β, γ].Perm [D1.model.angleAt 0, D1.model.angleAt 1, D1.model.angleAt 2] := by
    have := congr_angle_perm hmod
    rw [← h0, ← h1, ← h2]
    exact (show [Δ'.angleAt 0, Δ'.angleAt 1, Δ'.angleAt 2] = [vang Δ' 0, vang Δ' 1, vang Δ' 2] from rfl) ▸ this.symm
  have ht : [A, B, C].Perm [D1.target.angleAt 0, D1.target.angleAt 1, D1.target.angleAt 2] := hABC
  refine ⟨M, D1, rfl, (hStd M D1 hm ht).mpr hsq, hm, ?_⟩
  intro hp
  exact hnot (ht.trans (hp.trans hm.symm))



noncomputable def x6 : ℝ := arcsin (1 / 10)

theorem sin_x6 : sin x6 = 1 / 10 := Real.sin_arcsin (by norm_num) (by norm_num)

theorem x6_pos : 0 < x6 := Real.arcsin_pos.mpr (by norm_num)

theorem x6_lt : x6 < π / 6 := by
  by_contra h
  push Not at h
  have h1 : sin (π / 6) ≤ sin x6 :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (Real.arcsin_le_pi_div_two _) h
  rw [Real.sin_pi_div_six, sin_x6] at h1
  norm_num at h1

/-- `sin x >= 2 x / pi` on `[0, pi/2]`, used as `sin y >= c` for small `y` -/
theorem sin_ge {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ π / 2) : 2 / π * y ≤ sin y := Real.mul_le_sin h0 h1

theorem x6_ne_pi14 : 4 * x6 ≠ 2 * π / 7 := by
  intro h
  have hx : x6 = π / 14 := by linarith
  have := sin_ge (y := π / 14) (by positivity) (by linarith [pi_pos])
  rw [← hx, sin_x6] at this
  have h2 : 2 / π * (π / 14) = 1 / 7 := by field_simp; ring
  rw [hx] at this
  have h3 : sin (π / 14) = 1 / 10 := by rw [← hx]; exact sin_x6
  linarith

theorem x6_ne_pi10 : 4 * x6 ≠ 2 * π / 5 := by
  intro h
  have hx : x6 = π / 10 := by linarith
  have := sin_ge (y := π / 10) (by positivity) (by linarith [pi_pos])
  have h3 : sin (π / 10) = 1 / 10 := by rw [← hx]; exact sin_x6
  have h2 : 2 / π * (π / 10) = 1 / 5 := by field_simp; ring
  rw [h2, h3] at this
  linarith

theorem thm3_alt2_witness : ∃ (N : ℕ) (D : CongruentDissection N), IsSquare N ∧
    (∀ i j : Fin 3, i ≠ j → D.target.angleAt i ≠ D.target.angleAt j) ∧
    ¬ [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2].Perm
      [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] ∧
    ∃ A B C : ℝ, [A, B, C].Perm [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2] ∧ C = A / 2 + B ∧
      ∃ M K : ℤ, K ≠ 0 ∧ 2 * sin (A / 4) = (M : ℝ) / K ∧ IsSquare (2 * K ^ 2 - M ^ 2) := by
  have hpi := pi_pos
  set A : ℝ := 4 * x6 with hA
  set B : ℝ := (π - 3 * A / 2) / 2 with hB
  set C : ℝ := A / 2 + B with hC
  have hx0 := x6_pos
  have hx1 := x6_lt
  have hA0 : 0 < A := by rw [hA]; linarith
  have hB0 : 0 < B := by rw [hB, hA]; linarith
  have hsum : A + B + C = π := by rw [hC, hB]; ring
  obtain ⟨T, hT0, hT1⟩ := Erdos634.Draft.LaczFormal.exists_tri_angles hA0 hB0 (by rw [hC] at hsum; linarith [show 0 < C from by rw [hC]; linarith])
  have hT2 : T.angleAt 2 = C := by
    have := T.angleAt_sum; linarith
  have hABC : [A, B, C].Perm [T.angleAt 0, T.angleAt 1, T.angleAt 2] := by rw [hT0, hT1, hT2]
  have hsin : 2 * sin (A / 4) = ((5 : ℤ) : ℝ) / ((25 : ℤ) : ℝ) := by
    rw [hA, show 4 * x6 / 4 = x6 by ring, sin_x6]; norm_num
  obtain ⟨hex, hiff⟩ := B633NH.prop29_printed hABC rfl 5 25 (by norm_num) hsin
  have hsq : IsSquare (2 * (25 : ℤ) ^ 2 - 5 ^ 2) := ⟨35, by norm_num⟩
  have hnot : ¬ [A, B, C].Perm [A / 2, B, (π + A / 2) / 2] := by
    intro hp
    have hp' : [B, A, C].Perm [B, A / 2, (π + A / 2) / 2] :=
      (List.Perm.swap A B [C]).trans (hp.trans (List.Perm.swap B (A / 2) [(π + A / 2) / 2]))
    have h2 := (List.perm_cons B).mp hp'
    rcases Erdos634.Draft.BeesonOther633C.perm2 h2 with ⟨e1, -⟩ | ⟨e1, e2⟩ <;> linarith
  obtain ⟨n, D, hDt, hnsq, hm, hnr⟩ := glue2sq hABC hex hsq hiff hnot
  have hAB : A ≠ B := by
    intro h
    have : 4 * x6 = 2 * π / 7 := by rw [hB] at h; linarith
    exact x6_ne_pi14 this
  have hAC : A ≠ C := by
    intro h
    have : 4 * x6 = 2 * π / 5 := by rw [hC, hB] at h; linarith
    exact x6_ne_pi10 this
  have hBC : B ≠ C := by
    intro h; rw [hC] at h; linarith
  refine ⟨n, D, hnsq, ?_, ?_, A, B, C, ?_, rfl, 5, 25, by norm_num, hsin, hsq⟩
  · have n01 : T.angleAt 0 ≠ T.angleAt 1 := by rw [hT0, hT1]; exact hAB
    have n02 : T.angleAt 0 ≠ T.angleAt 2 := by rw [hT0, hT2]; exact hAC
    have n12 : T.angleAt 1 ≠ T.angleAt 2 := by rw [hT1, hT2]; exact hBC
    intro i j hij
    rw [hDt]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact n01 | exact n01.symm | exact n02 | exact n02.symm | exact n12 | exact n12.symm
  · exact hnr
  · rw [hDt]; exact hABC

end Erdos634.Draft.B633NL6
