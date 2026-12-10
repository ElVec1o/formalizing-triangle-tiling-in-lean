import Erdos634.Draft.AllWk104
import Erdos634.Draft.Wk79E

/-!
# Audit104A: fresh-reader audit leaf for Wk104 (2026-12-01). Not part of the record; controls and statement checks only.
-/

namespace Erdos634.Draft.Audit104

open scoped Classical RealInnerProductSpace Cardinal
open Erdos634.Geometry Erdos634.Draft.Wk38 Erdos634.Draft.Wk56 Erdos634.Draft.Wk104

/-! ## statements as elaborated -/
#print Erdos634.Draft.Wk56.wvec
#print Erdos634.Draft.Wk56.regPoly
#print Erdos634.Draft.Wk38.trapCoords
#print Erdos634.Draft.Wk38.frImg
#print Erdos634.Draft.Wk56.SimTrap
#print Erdos634.Draft.Wk56.SimTrapDec
#print Erdos634.Draft.Wk56.Thm2Stmt
#print Erdos634.Draft.Wk104.DecExactly
#print Erdos634.Draft.Wk104.Chain
#print Erdos634.Draft.Wk104.gcheck
#check @Erdos634.Draft.Wk104.exact_8
#check @Erdos634.Draft.Wk104.exact_18
#check @Erdos634.Draft.Wk104.thm2_upto18
#check @Erdos634.Draft.Wk104.chain_tiles
#check @Erdos634.Draft.Wk104.legs_ge_greedy
#check @Erdos634.Draft.Wk104.no_chain
#check @Erdos634.Draft.Wk104.leg_pos
#check @Erdos634.Draft.Wk104.simTrapDec_of_trapezoids
#check @Erdos634.Draft.Wk79.thm2_s_of
#print Erdos634.Draft.Wk66.sA
#print Erdos634.Draft.Wk66.simClass
#print Erdos634.Draft.Wk53.AllTriples

/-- `exact_8` with every project definition except the plane unfolded -/
theorem unfolded_8 (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ (c b h : ℝ) (F : Finset (Set Plane)), 0 < h ∧ 0 < b ∧ 0 < b - 2 * h * c ∧ F.card = 24 ∧
      (∀ T ∈ F, (∃ (O u v : Plane) (t : ℝ), 0 < t ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫ = 0 ∧
        T = {z | ∃ q : ℝ × ℝ, (0 ≤ q.2 ∧ q.2 ≤ t * h ∧ q.2 * c ≤ q.1 ∧ q.1 ≤ t * b - q.2 * c) ∧ z = O + q.1 • u + q.2 • v})
        ∧ (interior T).Nonempty) ∧
      ⋃₀ (F : Set (Set Plane)) = {z | ∀ k : Fin 8, ⟪Erdos634.Draft.Wk56.wvec 8 k, z⟫ ≤ ρ} ∧
      ∀ T ∈ F, ∀ T' ∈ F, T ≠ T' → Disjoint (interior T) (interior T') :=
  exact_8 ρ hρ

/-- every piece of an exact decomposition has positive area -/
theorem pos_area {S : Set Plane} {N : ℕ} (h : DecExactly S N) :
    ∃ F : Finset (Set Plane), F.card = N ∧ ⋃₀ (F : Set (Set Plane)) = S ∧ ∀ T ∈ F, 0 < MeasureTheory.volume T := by
  obtain ⟨c, b, h0, F, -, -, -, hN, hF, hU, -⟩ := h
  refine ⟨F, hN, hU, fun T hT => ?_⟩
  exact lt_of_lt_of_le (isOpen_interior.measure_pos _ (hF T hT).2) (MeasureTheory.measure_mono interior_subset)

/-- full Theorem 2 (`s(R_n) = ℵ₀`) for `3 <= n <= 18`, from the existing Wk79 bridge (Proposition 1) -/
theorem thm2_s_upto18 (n : ℕ) (h1 : 3 ≤ n) (h2 : n ≤ 18) (ρ : ℝ) (hρ : 0 < ρ) :
    Cardinal.mk (Erdos634.Draft.Wk66.sA (regPoly n ρ)) = Cardinal.aleph0 :=
  Erdos634.Draft.Wk79.thm2_s_of h1 (thm2_upto18 n h1 h2) hρ

/-! ## negative controls -/

/-- `R_7` has no one-link chain, for any data: broken chain data is rejected -/
theorem ctl_no_chain7_K0 (a b e y : ℕ → ℝ) : ¬ Chain 7 a b e y 0 := by
  intro H
  have h1 := H.ra 0 le_rfl
  rw [H.close, H.a0, H.e0] at h1
  have hy := H.ypos 0 le_rfl
  have hc : 1 / 2 < co 7 := by
    have e : co 7 = Real.cos (2 * Real.pi / 7) := by unfold co al; norm_num
    rw [e, ← Real.cos_pi_div_three]
    refine Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (by positivity) ?_ ?_
    · linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
  linarith

/-- the sign test rejects one link too few and one too many for `n = 7` -/
theorem ctl_g7_few : gcheck 623489801858733530525004884004 1 = false := by decide +kernel
theorem ctl_g7_many : gcheck 623489801858733530525004884004 3 = false := by decide +kernel
theorem ctl_g7_right : gcheck 623489801858733530525004884004 2 = true := by decide +kernel
theorem ctl_g18_many : gcheck 939692620785908384054109277324 38 = false := by decide +kernel

/-- the empty set has no one-piece decomposition (pieces are non-degenerate) -/
theorem ctl_empty_one : ¬ DecExactly (∅ : Set Plane) 1 := by
  rintro ⟨c, b, h, F, -, -, -, hN, hF, hU, -⟩
  obtain ⟨T, rfl⟩ := Finset.card_eq_one.mp hN
  obtain ⟨z, hz⟩ := (hF T (Finset.mem_singleton_self _)).2
  have : z ∈ (∅ : Set Plane) := by
    rw [← hU]
    simpa using interior_subset hz
  exact this

end Erdos634.Draft.Audit104

open Erdos634.Draft.Wk104 Erdos634.Draft.Audit104
#print axioms chain_tiles
#print axioms exact_7
#print axioms exact_8
#print axioms exact_9
#print axioms exact_10
#print axioms exact_11
#print axioms exact_12
#print axioms exact_13
#print axioms exact_14
#print axioms exact_15
#print axioms exact_16
#print axioms exact_17
#print axioms exact_18
#print axioms thm2_n7_21
#print axioms thm2_n8_24
#print axioms thm2_upto18
#print axioms legs_ge_greedy
#print axioms thm2_exact_of_greedy
#print axioms no_chain
#print axioms leg_pos
#print axioms simTrapDec_of_trapezoids
#print axioms wit_reduction
#print axioms Erdos634.Draft.Wk79.thm2_s_of
#print axioms unfolded_8
#print axioms pos_area
#print axioms thm2_s_upto18
#print axioms ctl_no_chain7_K0
#print axioms ctl_g7_few
#print axioms ctl_g7_many
#print axioms ctl_g7_right
#print axioms ctl_g18_many
#print axioms ctl_empty_one
