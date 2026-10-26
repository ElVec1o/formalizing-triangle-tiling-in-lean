import Mathlib
import Erdos634.Draft.B633NE
import Erdos634.Draft.LaczFormal9j
import Erdos634.Draft.LaczFormalSWWExist
import Erdos634.Draft.LaczFormalL35Print

/-!
# B633N batch F: Theorem 1, right to left: glue lemma and the cases (1), (2), (3)

NOTE, UNAUDITED.  Credit: Michael Beeson, Miklos Laczkovich, Yan X. Zhang (2604.03609 Thm 1, Section 5); Golomb and Snover-Waiveris-Williams (the biquadratic tilings, here
`LaczFormal.sww_sumsq_exists`, `sww_three_exists`); Laczkovich (DM 140, Thm 5.3 `isosceles_split`); Beeson-Rosu, Roșu, Paliy, Herdt.
Formalization debt, not progress on the /goal outcomes.

* `glue`: from the existence theorems of Laczkovich in their printed form (`PrintedConcl T alpha beta gamma`) and a "standard form" non-square statement, `NonSquareTiling T`.
* `case1_ns`: condition (1) (two equal angles, i.e. isosceles incl. equilateral) => `NonSquareTiling` (the altitude split, `N = 2`).
* `case2_ns`: condition (2) (right triangle with `tan A = M/K`, `M^2 + K^2` not a square) => `NonSquareTiling` (Golomb's biquadratic tiling, `N = M^2 + K^2`).
* `case3_ns`: condition (3) (the 30-60-90 triangle) => `NonSquareTiling` (`N = 3`).
-/

open Real Erdos634.Geometry
open Erdos634.Draft.BeesonOther633G Erdos634.Draft.BeesonOther633I Erdos634.Draft.B633NC Erdos634.LaczL35

namespace Erdos634.Draft.B633NF

variable {N : ℕ}

theorem vang_eq (T : Erdos634.Geometry.Tri) (k : Fin 3) : vang T k = T.angleAt k := rfl

theorem hasAngles_of_perm {T : Erdos634.Geometry.Tri} {A B C : ℝ}
    (h : [A, B, C].Perm [T.angleAt 0, T.angleAt 1, T.angleAt 2]) : HasAngles T A B C := by
  obtain ⟨σ, hσ⟩ := perm_equiv (a := ![A, B, C]) (b := T.angleAt) (by simpa using h)
  exact ⟨σ, by rw [vang_eq]; simpa using (hσ 0).symm, by rw [vang_eq]; simpa using (hσ 1).symm,
    by rw [vang_eq]; simpa using (hσ 2).symm⟩

theorem ang_pos (T : Erdos634.Geometry.Tri) (k : Fin 3) : 0 < T.angleAt k := Erdos634.MarchFlank.cornerAngle_pos T k

/-- The angles in a permutation list are positive and sum to `pi`. -/
theorem perm_facts {T : Erdos634.Geometry.Tri} {A B C : ℝ}
    (h : [A, B, C].Perm [T.angleAt 0, T.angleAt 1, T.angleAt 2]) : 0 < A ∧ 0 < B ∧ 0 < C ∧ A + B + C = π := by
  have mem : ∀ x ∈ [A, B, C], 0 < x := by
    intro x hx
    have := h.subset hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h | h <;> rw [h] <;> exact ang_pos T _
  refine ⟨mem A (by simp), mem B (by simp), mem C (by simp), ?_⟩
  have h1 := h.sum_eq
  have h2 := T.angleAt_sum
  simp at h1
  linarith

/-- **Glue.**  Existence (printed form) plus a standard-form non-square statement gives `NonSquareTiling T`. -/
theorem glue {T : Erdos634.Geometry.Tri} {A B C α β γ : ℝ}
    (hABC : [A, B, C].Perm [T.angleAt 0, T.angleAt 1, T.angleAt 2]) (hEx : PrintedConcl T α β γ)
    (hStd : ∀ (n : ℕ) (D : CongruentDissection n),
      [α, β, γ].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] →
      [A, B, C].Perm [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2] → ¬ IsSquare n) :
    NonSquareTiling T := by
  obtain ⟨Δ', h0, h1, h2, M, D, hc, hmod⟩ := hEx
  let D1 := retarget D T hc
  have hm : [α, β, γ].Perm [D1.model.angleAt 0, D1.model.angleAt 1, D1.model.angleAt 2] := by
    have := congr_angle_perm hmod
    rw [← h0, ← h1, ← h2]
    exact (show [Δ'.angleAt 0, Δ'.angleAt 1, Δ'.angleAt 2] = [vang Δ' 0, vang Δ' 1, vang Δ' 2] from rfl) ▸ this.symm
  have ht : [A, B, C].Perm [D1.target.angleAt 0, D1.target.angleAt 1, D1.target.angleAt 2] := hABC
  exact ⟨M, D1, hStd M D1 hm ht, List.Perm.refl _⟩

/-! ### case (1) -/

theorem not_sq_two : ¬ IsSquare 2 := Erdos634.Draft.LaczFormal.not_square_two

theorem case1_ns {T : Erdos634.Geometry.Tri} {A B C : ℝ}
    (hABC : [A, B, C].Perm [T.angleAt 0, T.angleAt 1, T.angleAt 2]) (hAB : A = B) : NonSquareTiling T := by
  obtain ⟨hA, hB, hC, hs⟩ := perm_facts hABC
  have hha := hasAngles_of_perm hABC
  obtain ⟨T', hc, v0, v1, v2⟩ := hha.canon
  have hiso : dist (T'.pts 2) (T'.pts 0) = dist (T'.pts 2) (T'.pts 1) :=
    iso_apex2 T' (by rw [v0, v1, hAB]) (by rw [v2]; linarith)
  obtain ⟨D, hD, -⟩ := Erdos634.Laczkovich9.isosceles_split T' hiso
  have hD' : D.target.carrier = T.carrier := by rw [hD, hc]
  exact ⟨2, retarget D T hD', not_sq_two, List.Perm.refl _⟩

/-! ### case (3) -/

theorem perm_of_tileAngles (D : CongruentDissection N) {x y z : ℝ}
    (h : Erdos634.Draft.LaczFormal.TileAngles D x y z) :
    [x, y, z].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] := by
  obtain ⟨σ, h0, h1, h2⟩ := h
  have := perm_reindex D.model.angleAt σ
  rw [h0, h1, h2] at this
  exact this

theorem case3_ns {T : Erdos634.Geometry.Tri} {A B C : ℝ}
    (hABC : [A, B, C].Perm [T.angleAt 0, T.angleAt 1, T.angleAt 2])
    (h3 : A = π / 6 ∧ B = π / 2 ∧ C = π / 3) : NonSquareTiling T := by
  obtain ⟨D, hs, hT⟩ := Erdos634.Draft.LaczFormal.sww_three_exists 1 one_pos
  obtain ⟨rfl, rfl, rfl⟩ := h3
  refine ⟨1 * 1 * 3, D, by simpa using Erdos634.Draft.LaczFormal.not_square_three, ?_⟩
  have p1 := perm_of_sim D hs
  have p2 := perm_of_tileAngles D hT
  have p3 : [π / 6, π / 2, π / 3].Perm [π / 6, π / 3, π / 2] := List.Perm.cons _ (List.Perm.swap _ _ _)
  exact p1.trans (p2.symm.trans (p3.symm.trans hABC))

/-! ### case (2) -/

theorem tan_of_legs (D : CongruentDissection N) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hk : D.model.angleAt k = π / 2) (M K : ℕ) (hM : 0 < M) (hK : 0 < K)
    (hl : D.model.oppLen i * K = D.model.oppLen j * M) :
    tan (D.model.angleAt i) = (M : ℝ) / K ∧ 0 < D.model.angleAt i ∧ D.model.angleAt i < π / 2 ∧
      D.model.angleAt j = π / 2 - D.model.angleAt i := by
  have hs := sum_ijk D.model i j k hij hik hjk
  have hj : D.model.angleAt j = π / 2 - D.model.angleAt i := by linarith
  have pi' := ang_pos D.model i
  have pj := ang_pos D.model j
  have hlt : D.model.angleAt i < π / 2 := by linarith
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  refine ⟨?_, pi', hlt, hj⟩
  have e1 := Erdos634.Geometry.A1Field.oppLen_eq D.model i
  have e2 := Erdos634.Geometry.A1Field.oppLen_eq D.model j
  have hc := Erdos634.Geometry.A1Field.circD_pos D.model
  have hcos : 0 < cos (D.model.angleAt i) := cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩
  rw [e1, e2, hj, sin_pi_div_two_sub] at hl
  rw [tan_eq_sin_div_cos, div_eq_div_iff hcos.ne' hKr.ne']
  have : Erdos634.Geometry.A1Field.circD D.model * (sin (D.model.angleAt i) * K - (M : ℝ) * cos (D.model.angleAt i)) = 0 := by linarith
  have h0 := (mul_eq_zero.mp this).resolve_left hc.ne'
  linarith

theorem case2_ns {T : Erdos634.Geometry.Tri} {A B C : ℝ}
    (hABC : [A, B, C].Perm [T.angleAt 0, T.angleAt 1, T.angleAt 2])
    (h2 : C = π / 2 ∧ ∃ M K : ℕ, 0 < M ∧ 0 < K ∧ tan A = (M : ℝ) / K ∧ ¬ IsSquare (M ^ 2 + K ^ 2)) :
    NonSquareTiling T := by
  obtain ⟨hC, M, K, hM, hK, htan, hns⟩ := h2
  obtain ⟨hA, hB, hC0, hs⟩ := perm_facts hABC
  obtain ⟨D, hsim, i, j, k, hij, hik, hjk, hkk, hl⟩ := Erdos634.Draft.LaczFormal.sww_sumsq_exists M K hM hK
  obtain ⟨ht, hp, hlt, hj⟩ := tan_of_legs D hij hik hjk hkk M K hM hK hl
  have hAlt : A < π / 2 := by linarith
  have m1 : A ∈ Set.Ioo (-(π / 2)) (π / 2) := ⟨by linarith [pi_pos], hAlt⟩
  have m2 : D.model.angleAt i ∈ Set.Ioo (-(π / 2)) (π / 2) := ⟨by linarith [pi_pos], hlt⟩
  have hAeq : A = D.model.angleAt i := Real.strictMonoOn_tan.injOn m1 m2 (by rw [htan, ht])
  have hBeq : B = D.model.angleAt j := by rw [hj]; linarith
  have hCeq : C = D.model.angleAt k := by rw [hC, hkk]
  obtain ⟨σ, s0, s1, s2⟩ := exists_perm3 i j k hij hik hjk
  have pm : [A, B, C].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] := by
    have := perm_reindex D.model.angleAt σ
    rw [s0, s1, s2] at this
    rw [hAeq, hBeq, hCeq]; exact this
  have p1 := perm_of_sim D hsim
  refine ⟨M * M + K * K, D, by simpa [sq] using hns, ?_⟩
  exact p1.trans (pm.symm.trans hABC)

#print axioms glue
#print axioms case1_ns
#print axioms case2_ns
#print axioms case3_ns

end Erdos634.Draft.B633NF
