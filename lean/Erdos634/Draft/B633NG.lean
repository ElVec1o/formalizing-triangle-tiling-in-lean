import Mathlib
import Erdos634.Draft.B633NF

/-!
# B633N batch G: Theorem 1, right to left, cases (4)-(8) and the full equivalence modulo the four elliptic-curve facts

NOTE, UNAUDITED.  Credit: Michael Beeson, Miklos Laczkovich, Yan X. Zhang (2604.03609 Thm 1, Props 19-22, 26-31, Section 5); Laczkovich (DM 140 Thms 2.4, 2.5 in the
printed form of `LaczL35`); Beeson (1206.2229 Thm 4, as `BeesonMap27c.t10_dis`); Cohen; Beeson-Rosu, Roșu, Paliy, Herdt.
Formalization debt, not progress on the /goal outcomes.

HYPOTHESES OF THE ASSEMBLY (named, loud): `E19 E20 E21 E22` of `B633ND` (rank 0 of four elliptic curves, Props 19-22 of the paper; pure number theory).
Everything else in `thm1_iff` is a Lean theorem (standard axioms): Laczkovich's existence theorems (UNAUDITED internal Lean statements `LaczL35.thm24_printed`, `thm25_printed`),
the SWW reptile tilings, Beeson's Thm 4 for real dissections, the side decomposition, the forward direction `thm1_forward_unc`.
-/

open Real Erdos634.Geometry
open Erdos634.Draft.BeesonOther633A Erdos634.Draft.BeesonOther633G Erdos634.Draft.BeesonOther633I Erdos634.Draft.B633NC
  Erdos634.Draft.B633ND Erdos634.Draft.B633NF Erdos634.LaczL35

namespace Erdos634.Draft.B633NG

theorem comm_symm {α β : ℝ} (h : Comm α β) : Comm β α := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩ <;> rw [show π - β - α = π - α - β by ring]
  · exact h2
  · exact h1

theorem cond2_swap {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hs : α + β = 2 * π / 3) (hr : Cond2 α) : Cond2 β := by
  have hpi := pi_pos
  have c1 := (prop10_cond_iff hα (by linarith)).2 hr
  have c2 := (prop10_comm_iff (Or.inr hs)).2 c1
  have c3 := comm_symm c2
  have c4 := (prop10_comm_iff (Or.inr (by linarith : β + α = 2 * π / 3))).1 c3
  exact (prop10_cond_iff hβ (by linarith)).1 c4

theorem thm25_data {α : ℝ} (hα : 0 < α) (hπ : α < π) (hr : Cond2 α) :
    (∃ u : ℚ, √3 * sin α = u) ∧ (∃ v : ℚ, cos α = v) := by
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := (prop10_cond_iff hα hπ).2 hr
  exact ⟨⟨u, hu.symm⟩, ⟨v, hv.symm⟩⟩

theorem perm_mid {A B C : ℝ} {L : List ℝ} (h : [A, B, C].Perm L) : [A, C, B].Perm L :=
  (List.Perm.cons A (List.Perm.swap B C [])).trans h

/-! ### case (4) -/

theorem ns4 (hE : E19) {T : Erdos634.Geometry.Tri} {A B C : ℝ}
    (hABC : [A, B, C].Perm [T.angleAt 0, T.angleAt 1, T.angleAt 2]) (hC : C = π / 3) (hAB : A < B)
    (hr : Cond2 A) : NonSquareTiling T := by
  have hpi := pi_pos
  obtain ⟨hA, hB, hC0, hs⟩ := perm_facts hABC
  have h1 : A < π / 3 := by linarith
  obtain ⟨hu, hv⟩ := thm25_data hA (by linarith) hr
  have hha : HasAngles T A (A + (π / 3 - A)) (A + 2 * (π / 3 - A)) := by
    have e1 : A + (π / 3 - A) = C := by linarith
    have e2 : A + 2 * (π / 3 - A) = B := by linarith
    rw [e1, e2]; exact hasAngles_of_perm (perm_mid hABC)
  have hEx := thm25_printed A (π / 3 - A) (2 * π / 3) hA h1 hu hv rfl rfl T
    (Or.inr (Or.inr (Or.inr (Or.inl hha))))
  refine glue hABC hEx ?_
  intro n D hm ht
  have e1 : A + (π / 3 - A) = C := by linarith
  have e2 : A + 2 * (π / 3 - A) = B := by linarith
  have ht' : [A, A + 2 * (π / 3 - A), A + (π / 3 - A)].Perm [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2] := by
    rw [e1, e2]; exact ht
  obtain ⟨D', m0, m1, m2, t0, t1, t2⟩ := std_form D hm ht'
  exact prop26_ns hE D' hA h1 hr m0 m1 m2 t0 t1 t2

theorem case4_ns (hE : E19) {T : Erdos634.Geometry.Tri} {A B C : ℝ}
    (hABC : [A, B, C].Perm [T.angleAt 0, T.angleAt 1, T.angleAt 2])
    (h : C = π / 3 ∧ ∃ r : ℚ, (r : ℝ) = √3 * tan (A / 2)) : NonSquareTiling T := by
  obtain ⟨hC, hr⟩ := h
  have hpi := pi_pos
  obtain ⟨hA, hB, hC0, hs⟩ := perm_facts hABC
  by_cases hq : ∃ q : ℚ, A = q * π
  · obtain ⟨h1, h2⟩ := B633NB.red4 hA hB hs hC hq hr
    exact case1_ns hABC (by rw [h1, h2])
  · rcases lt_trichotomy A B with hlt | heq | hgt
    · exact ns4 hE hABC hC hlt hr
    · exact case1_ns hABC heq
    · have hr' : Cond2 B := cond2_swap hA hB (by linarith) hr
      have hBAC : [B, A, C].Perm [T.angleAt 0, T.angleAt 1, T.angleAt 2] := (List.Perm.swap A B [C]).trans hABC
      exact ns4 hE hBAC hC hgt hr'

/-! ### case (5) -/

theorem case5_ns (hE : E21) {T : Erdos634.Geometry.Tri} {A B C : ℝ}
    (hABC : [A, B, C].Perm [T.angleAt 0, T.angleAt 1, T.angleAt 2])
    (h : B = 2 * A ∧ ∃ r : ℚ, (r : ℝ) = √3 * tan (A / 2)) : NonSquareTiling T := by
  obtain ⟨hB2, hr⟩ := h
  have hpi := pi_pos
  obtain ⟨hA, hB, hC0, hs⟩ := perm_facts hABC
  by_cases hq : ∃ q : ℚ, A = q * π
  · exact (B633NB.red5 hA hC0 hs hB2 hq hr).elim
  · have h1 : A < π / 3 := by linarith
    have hCe : C = π - 3 * A := by linarith
    obtain ⟨hu, hv⟩ := thm25_data hA (by linarith) hr
    have hha : HasAngles T A (2 * A) (π - 3 * A) := by
      rw [← hB2, ← hCe]; exact hasAngles_of_perm hABC
    have hEx := thm25_printed A (π / 3 - A) (2 * π / 3) hA h1 hu hv rfl rfl T
      (Or.inr (Or.inl hha))
    refine glue hABC hEx ?_
    intro n D hm ht
    have ht' : [A, 2 * A, π - 3 * A].Perm [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2] := by
      rw [← hB2, ← hCe]; exact ht
    obtain ⟨D', m0, m1, m2, t0, t1, t2⟩ := std_form D hm ht'
    exact prop28_ns hE D' hA h1 hr m0 m1 m2 t0 t1 t2

/-! ### case (6) -/

theorem case6_ns (hE : E20) {T : Erdos634.Geometry.Tri} {A B C : ℝ}
    (hABC : [A, B, C].Perm [T.angleAt 0, T.angleAt 1, T.angleAt 2])
    (h : B = 2 * A ∧ ∃ q : ℚ, (q : ℝ) = sin (A / 2)) : NonSquareTiling T := by
  obtain ⟨hB2, hr⟩ := h
  have hpi := pi_pos
  obtain ⟨hA, hB, hC0, hs⟩ := perm_facts hABC
  by_cases hq : ∃ q : ℚ, A = q * π
  · exact (B633NB.red6 hA hC0 hs hB2 hq hr).elim
  · have h1 : A < π / 3 := by linarith
    have hCe : C = π - 3 * A := by linarith
    obtain ⟨q, hq'⟩ := hr
    have hha : HasAngles T A (2 * A) (2 * ((π - 3 * A) / 2)) := by
      rw [← hB2, show 2 * ((π - 3 * A) / 2) = C by linarith]; exact hasAngles_of_perm hABC
    have hEx := thm24_printed A ((π - 3 * A) / 2) ((π + A) / 2) hA h1 ⟨q, hq'.symm⟩ rfl rfl T
      (Or.inr (Or.inr (Or.inr (Or.inl hha))))
    refine glue hABC hEx ?_
    intro n D hm ht
    have ht' : [A, 2 * A, π - 3 * A].Perm [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2] := by
      rw [← hB2, ← hCe]; exact ht
    obtain ⟨D', m0, m1, m2, t0, t1, t2⟩ := std_form D hm ht'
    exact B633NE.prop27_ns hE D' q hA h1 hq'.symm m0 m1 m2 t0 t1 t2

/-! ### case (7) -/

theorem case7_ns {T : Erdos634.Geometry.Tri} {A B C : ℝ}
    (hABC : [A, B, C].Perm [T.angleAt 0, T.angleAt 1, T.angleAt 2])
    (h : C = A / 2 + B ∧ ∃ M K : ℤ, K ≠ 0 ∧ 2 * sin (A / 4) = (M : ℝ) / K ∧ ¬ IsSquare (2 * K ^ 2 - M ^ 2)) :
    NonSquareTiling T := by
  obtain ⟨hCe, M, K, hK, hMK, hns⟩ := h
  have hpi := pi_pos
  obtain ⟨hA, hB, hC0, hs⟩ := perm_facts hABC
  by_cases hq : ∃ q : ℚ, A = q * π
  · exact (B633NB.red7 hA hB hC0 hs hCe hq ⟨M, K, hK, hMK⟩).elim
  · have hrel : 3 * (A / 2) + 2 * B = π := by linarith
    have h1 : A / 2 < π / 3 := by linarith
    have hKr : (K : ℝ) ≠ 0 := by exact_mod_cast hK
    have hq2 : ∃ q : ℚ, sin (A / 2 / 2) = q := by
      refine ⟨(M : ℚ) / (2 * K), ?_⟩
      have : sin (A / 4) = (M : ℝ) / K / 2 := by linarith
      rw [show A / 2 / 2 = A / 4 by ring, this]; push_cast; field_simp
    have hβ : B = (π - 3 * (A / 2)) / 2 := by linarith
    have hha : HasAngles T ((π - 3 * (A / 2)) / 2) (2 * (A / 2)) (A / 2 + (π - 3 * (A / 2)) / 2) := by
      rw [← hβ, show 2 * (A / 2) = A by ring, ← hCe]
      exact hasAngles_of_perm ((List.Perm.swap A B [C]).trans hABC)
    have hEx := thm24_printed (A / 2) ((π - 3 * (A / 2)) / 2) ((π + A / 2) / 2) (by linarith) h1 hq2 rfl rfl T
      (Or.inr (Or.inr (Or.inr (Or.inr hha))))
    refine glue hABC hEx ?_
    intro n D hm ht
    have e1 : (π - 3 * (A / 2)) / 2 = B := hβ.symm
    have e2 : (π + A / 2) / 2 = π - A / 2 - B := by linarith
    rw [e1, e2] at hm
    have htar : [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2].Perm [2 * (A / 2), B, A / 2 + B] := by
      rw [show 2 * (A / 2) = A by ring, ← hCe]; exact ht.symm
    exact B633NE.case7_ns D hrel hm htar M K hK (by rw [show A / 2 / 2 = A / 4 by ring]; exact hMK) hns

/-! ### case (8) -/

theorem case8_ns (hE : E22) {T : Erdos634.Geometry.Tri} {A B C : ℝ}
    (hABC : [A, B, C].Perm [T.angleAt 0, T.angleAt 1, T.angleAt 2])
    (h : C = 2 * A + B / 2 ∧ ∃ r : ℚ, (r : ℝ) = √3 * tan (A / 2)) : NonSquareTiling T := by
  obtain ⟨hCe, hr⟩ := h
  have hpi := pi_pos
  obtain ⟨hA, hB, hC0, hs⟩ := perm_facts hABC
  by_cases hq : ∃ q : ℚ, A = q * π
  · exact (B633NB.red8 hA hB hs hCe hq hr).elim
  · have h1 : A < π / 3 := by linarith
    have hβ : B / 2 = π / 3 - A := by linarith
    obtain ⟨hu, hv⟩ := thm25_data hA (by linarith) hr
    have hha : HasAngles T A (2 * (π / 3 - A)) (2 * A + (π / 3 - A)) := by
      rw [← hβ, show 2 * (B / 2) = B by ring, show 2 * A + B / 2 = C by linarith]
      exact hasAngles_of_perm hABC
    have hEx := thm25_printed A (π / 3 - A) (2 * π / 3) hA h1 hu hv rfl rfl T
      (Or.inr (Or.inr (Or.inl hha)))
    refine glue hABC hEx ?_
    intro n D hm ht
    have ht' : [A, 2 * (π / 3 - A), 2 * A + (π / 3 - A)].Perm [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2] := by
      rw [← hβ, show 2 * (B / 2) = B by ring, show 2 * A + B / 2 = C by linarith]; exact ht
    obtain ⟨D', m0, m1, m2, t0, t1, t2⟩ := std_form D hm ht'
    exact prop30_ns hE D' hA h1 hr m0 m1 m2 t0 t1 t2

/-! ### the equivalence -/

/-- **Theorem 1, right to left**, modulo the four elliptic-curve facts. -/
theorem thm1_backward (h19 : E19) (h20 : E20) (h21 : E21) (h22 : E22) (T : Erdos634.Geometry.Tri) :
    ThmOneRHS T → NonSquareTiling T := by
  rintro ⟨A, B, C, hABC, h | h | h | h | h | h | h | h⟩
  · exact case1_ns hABC h
  · exact case2_ns hABC (by obtain ⟨hC, M, K, hM, hK, ht, hn⟩ := h; exact ⟨hC, M, K, hM, hK, ht, hn⟩)
  · exact case3_ns hABC h
  · exact case4_ns h19 hABC h
  · exact case5_ns h21 hABC h
  · exact case6_ns h20 hABC h
  · exact case7_ns hABC h
  · exact case8_ns h22 hABC h

theorem rhs_of_perm {T U : Erdos634.Geometry.Tri}
    (hp : [U.angleAt 0, U.angleAt 1, U.angleAt 2].Perm [T.angleAt 0, T.angleAt 1, T.angleAt 2]) (h : ThmOneRHS U) :
    ThmOneRHS T := by
  obtain ⟨A, B, C, h1, h2⟩ := h
  exact ⟨A, B, C, h1.trans hp, h2⟩

/-- **Theorem 1 of Beeson-Laczkovich-Zhang (Erdos 633) as a Lean statement**, modulo the four named elliptic-curve facts `E19 E20 E21 E22`. -/
theorem thm1_iff (h19 : E19) (h20 : E20) (h21 : E21) (h22 : E22) : Thm1Statement := by
  intro T
  refine ⟨?_, thm1_backward h19 h20 h21 h22 T⟩
  rintro ⟨N, D, hN, hp⟩
  exact rhs_of_perm hp (Erdos634.Draft.B633NA.thm1_forward_unc D hN)

#print axioms thm1_forward_cong
#print axioms ns4
#print axioms case4_ns
#print axioms case5_ns
#print axioms case6_ns
#print axioms case7_ns
#print axioms case8_ns
#print axioms thm1_backward
#print axioms thm1_iff

end Erdos634.Draft.B633NG
