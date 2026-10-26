import Mathlib
import Erdos634.Draft.B633NG

/-!
# B633N batch H: Corollary 7 (unconditional) and the printed forms of Props 26-31 ("a tiling exists" and "any such tiling has a non-square number of tiles")

SUPERSEDED (2026-10-26, audit gap G8): the hypotheses `E19`..`E22` ("modulo" below) are proved (`B633EG.e19`..`e22`); unconditional forms in `B633EG` (`thm1_iff_unc`, `prop26_unc`..`prop30_unc`); statements below kept unchanged.

NOTE, UNAUDITED.  Credit: Michael Beeson, Miklos Laczkovich, Yan X. Zhang (2604.03609: Cor 7, Props 26-31 and printed proofs); Laczkovich (DM 140 Thms 2.4, 2.5); Beeson (1206.2229 Thm 4);
Snover-Waiveris-Williams; Beeson-Rosu, Roșu, Paliy, Herdt.  Formalization debt, not progress on the /goal outcomes.

* `cor7`: **Corollary 7**, UNCONDITIONAL (no elliptic-curve hypothesis): for a triangle with commensurable angles, `NonSquareTiling T` iff isosceles, or right with `tan A = M/K` and `M^2+K^2`
  not a square, or the 30-60-90 triangle.  (Forward: `thm1_forward_unc` + the reductions `red4`..`red8`; backward: `case1_ns`, `case2_ns`, `case3_ns`.)
* `prop31_printed` (UNCONDITIONAL), `prop26_printed` (E19), `prop27_printed` (E20), `prop28_printed` (E21), `prop30_printed` (E22), `prop29_printed` (unconditional iff):
  each states (1) a tiling by the printed tile exists (Laczkovich DM 140 Thm 2.4 / 2.5, the internal Lean statements `LaczL35.thm24_printed`, `thm25_printed`) and (2) for ANY
  `CongruentDissection` of a triangle with the angles of `T` by a tile with the printed angles, the number of tiles is not a square (Prop 29: is a square iff `2K^2 - M^2` is).
-/

open Real Erdos634.Geometry
open Erdos634.Draft.BeesonOther633A Erdos634.Draft.BeesonOther633G Erdos634.Draft.BeesonOther633I Erdos634.Draft.B633NC
  Erdos634.Draft.B633ND Erdos634.Draft.B633NF Erdos634.Draft.B633NG Erdos634.LaczL35

namespace Erdos634.Draft.B633NH

/-! ### Corollary 7 -/

theorem cor7 (T : Erdos634.Geometry.Tri) (hcomm : ∀ k, ∃ q : ℚ, T.angleAt k = q * π) :
    NonSquareTiling T ↔ ∃ A B C : ℝ, [A, B, C].Perm [T.angleAt 0, T.angleAt 1, T.angleAt 2] ∧ (C1 A B C ∨ C2 A B C ∨ C3 A B C) := by
  constructor
  · rintro ⟨N, D, hN, hp⟩
    obtain ⟨A, B, C, hABC, h⟩ := rhs_of_perm hp (Erdos634.Draft.B633NA.thm1_forward_unc D hN)
    obtain ⟨hA, hB, hC0, hs⟩ := perm_facts hABC
    have hq : ∃ q : ℚ, A = q * π := by
      have hm : A ∈ [T.angleAt 0, T.angleAt 1, T.angleAt 2] := hABC.subset (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h
      · rw [h]; exact hcomm 0
      · rw [h]; exact hcomm 1
      · rw [h]; exact hcomm 2
    refine ⟨A, B, C, hABC, ?_⟩
    rcases h with h | h | h | ⟨hC, hr⟩ | ⟨hB2, hr⟩ | ⟨hB2, hr⟩ | ⟨hCe, M, K, hK, hMK, -⟩ | ⟨hCe, hr⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · obtain ⟨h1, h2⟩ := B633NB.red4 hA hB hs hC hq hr
      exact Or.inl (show A = B by rw [h1, h2])
    · exact (B633NB.red5 hA hC0 hs hB2 hq hr).elim
    · exact (B633NB.red6 hA hC0 hs hB2 hq hr).elim
    · exact (B633NB.red7 hA hB hC0 hs hCe hq ⟨M, K, hK, hMK⟩).elim
    · exact (B633NB.red8 hA hB hs hCe hq hr).elim
  · rintro ⟨A, B, C, hABC, h | h | h⟩
    · exact case1_ns hABC h
    · exact case2_ns hABC (by obtain ⟨hC, M, K, hM, hK, ht, hn⟩ := h; exact ⟨hC, M, K, hM, hK, ht, hn⟩)
    · exact case3_ns hABC h

/-! ### Prop 31 (printed) -/

theorem prop31_printed {T : Erdos634.Geometry.Tri} {A B : ℝ}
    (hABC : [A, B, π / 3].Perm [T.angleAt 0, T.angleAt 1, T.angleAt 2])
    (hr : ∃ r : ℚ, (r : ℝ) = √3 * tan (A / 4)) :
    PrintedConcl T (A / 2) (B / 2) (2 * π / 3) ∧
      ∀ (n : ℕ) (D : CongruentDissection n),
        [A / 2, B / 2, 2 * π / 3].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] →
        [A, B, π / 3].Perm [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2] → ¬ IsSquare n := by
  have hpi := pi_pos
  obtain ⟨hA, hB, -, hs⟩ := perm_facts hABC
  have h1 : A / 2 < π / 3 := by linarith
  have hr' : Cond2 (A / 2) := by
    obtain ⟨r, hr⟩ := hr
    exact ⟨r, by rw [hr, show A / 2 / 2 = A / 4 by ring]⟩
  have hβ : B / 2 = π / 3 - A / 2 := by linarith
  refine ⟨?_, ?_⟩
  · have hT : HasAngles T (2 * (A / 2)) (2 * (π / 3 - A / 2)) ((A / 2) + (π / 3 - A / 2)) := by
      rw [← hβ, show 2 * (A / 2) = A by ring, show 2 * (B / 2) = B by ring,
        show A / 2 + B / 2 = π / 3 by linarith]
      exact hasAngles_of_perm hABC
    have := Erdos634.Draft.BeesonOther633E.prop31_exists (by linarith) h1 hr' rfl T hT
    rw [← hβ] at this; exact this
  · intro n D hm ht
    have hm' : [A / 2, π / 3 - A / 2, 2 * π / 3].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] := by
      rw [← hβ]; exact hm
    have ht' : [2 * (A / 2), 2 * (π / 3 - A / 2), π / 3].Perm [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2] := by
      rw [← hβ, show 2 * (A / 2) = A by ring, show 2 * (B / 2) = B by ring]; exact ht
    obtain ⟨D', m0, m1, m2, t0, t1, t2⟩ := std_form D hm' ht'
    exact prop31_unc D' (by linarith) h1 hr' m0 m1 m2 t0 t1 t2

/-! ### Prop 26 (printed) -/

theorem prop26_printed (hE : E19) {T : Erdos634.Geometry.Tri} {A B : ℝ}
    (hABC : [A, B, π / 3].Perm [T.angleAt 0, T.angleAt 1, T.angleAt 2]) (hAB : A < B)
    (hr : Cond2 A) :
    PrintedConcl T A (π / 3 - A) (2 * π / 3) ∧
      ∀ (n : ℕ) (D : CongruentDissection n),
        [A, π / 3 - A, 2 * π / 3].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] →
        [A, B, π / 3].Perm [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2] → ¬ IsSquare n := by
  have hpi := pi_pos
  obtain ⟨hA, hB, -, hs⟩ := perm_facts hABC
  have h1 : A < π / 3 := by linarith
  obtain ⟨hu, hv⟩ := thm25_data hA (by linarith) hr
  have e1 : A + (π / 3 - A) = π / 3 := by linarith
  have e2 : A + 2 * (π / 3 - A) = B := by linarith
  refine ⟨?_, ?_⟩
  · have hha : HasAngles T A (A + (π / 3 - A)) (A + 2 * (π / 3 - A)) := by
      rw [e1, e2]; exact hasAngles_of_perm (perm_mid hABC)
    exact thm25_printed A (π / 3 - A) (2 * π / 3) hA h1 hu hv rfl rfl T (Or.inr (Or.inr (Or.inr (Or.inl hha))))
  · intro n D hm ht
    have ht' : [A, A + 2 * (π / 3 - A), A + (π / 3 - A)].Perm [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2] := by
      rw [e1, e2]; exact ht
    obtain ⟨D', m0, m1, m2, t0, t1, t2⟩ := std_form D hm ht'
    exact prop26_ns hE D' hA h1 hr m0 m1 m2 t0 t1 t2

/-! ### Prop 28 (printed) -/

theorem prop28_printed (hE : E21) {T : Erdos634.Geometry.Tri} {A : ℝ}
    (hABC : [A, 2 * A, π - 3 * A].Perm [T.angleAt 0, T.angleAt 1, T.angleAt 2])
    (hr : Cond2 A) :
    PrintedConcl T A (π / 3 - A) (2 * π / 3) ∧
      ∀ (n : ℕ) (D : CongruentDissection n),
        [A, π / 3 - A, 2 * π / 3].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] →
        [A, 2 * A, π - 3 * A].Perm [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2] → ¬ IsSquare n := by
  have hpi := pi_pos
  obtain ⟨hA, hB, hC, hs⟩ := perm_facts hABC
  have h1 : A < π / 3 := by linarith
  obtain ⟨hu, hv⟩ := thm25_data hA (by linarith) hr
  refine ⟨?_, ?_⟩
  · exact thm25_printed A (π / 3 - A) (2 * π / 3) hA h1 hu hv rfl rfl T
      (Or.inr (Or.inl (hasAngles_of_perm hABC)))
  · intro n D hm ht
    obtain ⟨D', m0, m1, m2, t0, t1, t2⟩ := std_form D hm ht
    exact prop28_ns hE D' hA h1 hr m0 m1 m2 t0 t1 t2

/-! ### Prop 30 (printed) -/

theorem prop30_printed (hE : E22) {T : Erdos634.Geometry.Tri} {A B C : ℝ}
    (hABC : [A, B, C].Perm [T.angleAt 0, T.angleAt 1, T.angleAt 2]) (hCe : C = 2 * A + B / 2)
    (hr : Cond2 A) :
    PrintedConcl T A (B / 2) (2 * π / 3) ∧
      ∀ (n : ℕ) (D : CongruentDissection n),
        [A, B / 2, 2 * π / 3].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] →
        [A, B, C].Perm [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2] → ¬ IsSquare n := by
  have hpi := pi_pos
  obtain ⟨hA, hB, hC0, hs⟩ := perm_facts hABC
  have h1 : A < π / 3 := by linarith
  have hβ : B / 2 = π / 3 - A := by linarith
  obtain ⟨hu, hv⟩ := thm25_data hA (by linarith) hr
  refine ⟨?_, ?_⟩
  · have hha : HasAngles T A (2 * (B / 2)) (2 * A + B / 2) := by
      rw [show 2 * (B / 2) = B by ring, ← hCe]; exact hasAngles_of_perm hABC
    rw [hβ] at hha ⊢
    exact thm25_printed A (π / 3 - A) (2 * π / 3) hA h1 hu hv rfl rfl T (Or.inr (Or.inr (Or.inl hha)))
  · intro n D hm ht
    rw [hβ] at hm
    have ht' : [A, 2 * (π / 3 - A), 2 * A + (π / 3 - A)].Perm [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2] := by
      rw [← hβ, show 2 * (B / 2) = B by ring, show 2 * A + B / 2 = C by linarith]; exact ht
    obtain ⟨D', m0, m1, m2, t0, t1, t2⟩ := std_form D hm ht'
    exact prop30_ns hE D' hA h1 hr m0 m1 m2 t0 t1 t2

/-! ### Prop 27 (printed) -/

theorem prop27_printed (hE : E20) {T : Erdos634.Geometry.Tri} {A : ℝ}
    (hABC : [A, 2 * A, π - 3 * A].Perm [T.angleAt 0, T.angleAt 1, T.angleAt 2])
    (q : ℚ) (hq : (q : ℝ) = sin (A / 2)) :
    PrintedConcl T A ((π - 3 * A) / 2) ((π + A) / 2) ∧
      ∀ (n : ℕ) (D : CongruentDissection n),
        [A, (π - 3 * A) / 2, (π + A) / 2].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] →
        [A, 2 * A, π - 3 * A].Perm [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2] → ¬ IsSquare n := by
  have hpi := pi_pos
  obtain ⟨hA, hB, hC, hs⟩ := perm_facts hABC
  have h1 : A < π / 3 := by linarith
  refine ⟨?_, ?_⟩
  · have hha : HasAngles T A (2 * A) (2 * ((π - 3 * A) / 2)) := by
      rw [show 2 * ((π - 3 * A) / 2) = π - 3 * A by ring]; exact hasAngles_of_perm hABC
    exact thm24_printed A ((π - 3 * A) / 2) ((π + A) / 2) hA h1 ⟨q, hq.symm⟩ rfl rfl T
      (Or.inr (Or.inr (Or.inr (Or.inl hha))))
  · intro n D hm ht
    obtain ⟨D', m0, m1, m2, t0, t1, t2⟩ := std_form D hm ht
    exact B633NE.prop27_ns hE D' q hA h1 hq.symm m0 m1 m2 t0 t1 t2

/-! ### Prop 29 (printed) -/

theorem prop29_printed {T : Erdos634.Geometry.Tri} {A B C : ℝ}
    (hABC : [A, B, C].Perm [T.angleAt 0, T.angleAt 1, T.angleAt 2]) (hCe : C = A / 2 + B)
    (M K : ℤ) (hK : K ≠ 0) (hMK : 2 * sin (A / 4) = (M : ℝ) / K) :
    PrintedConcl T (A / 2) B ((π + A / 2) / 2) ∧
      ∀ (n : ℕ) (D : CongruentDissection n),
        [A / 2, B, (π + A / 2) / 2].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] →
        [A, B, C].Perm [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2] →
        (IsSquare n ↔ IsSquare (2 * K ^ 2 - M ^ 2)) := by
  have hpi := pi_pos
  obtain ⟨hA, hB, hC0, hs⟩ := perm_facts hABC
  have hrel : 3 * (A / 2) + 2 * B = π := by linarith
  have h1 : A / 2 < π / 3 := by linarith
  have hKr : (K : ℝ) ≠ 0 := by exact_mod_cast hK
  have hβ : B = (π - 3 * (A / 2)) / 2 := by linarith
  refine ⟨?_, ?_⟩
  · have hq2 : ∃ q : ℚ, sin (A / 2 / 2) = q := by
      refine ⟨(M : ℚ) / (2 * K), ?_⟩
      have : sin (A / 4) = (M : ℝ) / K / 2 := by linarith
      rw [show A / 2 / 2 = A / 4 by ring, this]; push_cast; field_simp
    have hha : HasAngles T ((π - 3 * (A / 2)) / 2) (2 * (A / 2)) (A / 2 + (π - 3 * (A / 2)) / 2) := by
      rw [← hβ, show 2 * (A / 2) = A by ring, ← hCe]
      exact hasAngles_of_perm ((List.Perm.swap A B [C]).trans hABC)
    have := thm24_printed (A / 2) ((π - 3 * (A / 2)) / 2) ((π + A / 2) / 2) (by linarith) h1 hq2 rfl rfl T
      (Or.inr (Or.inr (Or.inr (Or.inr hha))))
    rw [← hβ] at this; exact this
  · intro n D hm ht
    have e2 : (π + A / 2) / 2 = π - A / 2 - B := by linarith
    rw [e2] at hm
    have htar : [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2].Perm [2 * (A / 2), B, A / 2 + B] := by
      rw [show 2 * (A / 2) = A by ring, ← hCe]; exact ht.symm
    have hMK' : 2 * sin (A / 2 / 2) = (M : ℝ) / K := by rw [show A / 2 / 2 = A / 4 by ring]; exact hMK
    constructor
    · intro hsq
      by_contra hns
      exact B633NE.case7_ns D hrel hm htar M K hK hMK' hns hsq
    · rintro ⟨w, hw⟩
      obtain ⟨m, k, hk, hmk, hN⟩ := Erdos634.Draft.B633NA.thm4hyp D (A / 2) B hrel hm htar
      have hkr : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      have hMk : M * k = m * K := by
        have : (M : ℝ) * k = m * K := by
          have h2 : (M : ℝ) / K = (m : ℝ) / k := by rw [← hMK', hmk]
          field_simp at h2; linarith
        exact_mod_cast this
      have hX : (2 * K ^ 2 - M ^ 2) * k ^ 2 = K ^ 2 * (n : ℤ) := by
        have h1' : (n : ℤ) = 2 * k ^ 2 - m ^ 2 := by linarith
        rw [h1']
        have : M ^ 2 * k ^ 2 = m ^ 2 * K ^ 2 := by rw [← mul_pow, ← mul_pow, hMk]
        linear_combination (-1 : ℤ) * this
      have hkq : (k : ℚ) ≠ 0 := by exact_mod_cast hk
      have hKq : (K : ℚ) ≠ 0 := by exact_mod_cast hK
      apply Int.isSquare_natCast_iff.mp
      apply Rat.isSquare_intCast_iff.mp
      refine ⟨(w * k : ℤ) / K, ?_⟩
      have hXq : (((2 * K ^ 2 - M ^ 2) * k ^ 2 : ℤ) : ℚ) = ((K ^ 2 * (n : ℤ) : ℤ) : ℚ) := by rw [hX]
      push_cast at hXq ⊢
      have hw' : ((2 * K ^ 2 - M ^ 2 : ℤ) : ℚ) = w * w := by exact_mod_cast hw
      push_cast at hw'
      rw [hw'] at hXq
      field_simp
      linear_combination (-1 : ℚ) * hXq

#print axioms cor7
#print axioms prop31_printed
#print axioms prop26_printed
#print axioms prop27_printed
#print axioms prop28_printed
#print axioms prop30_printed
#print axioms prop29_printed

end Erdos634.Draft.B633NH
