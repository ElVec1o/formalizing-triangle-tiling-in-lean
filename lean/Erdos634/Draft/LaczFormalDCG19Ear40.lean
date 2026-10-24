-- Draft/LaczFormalDCG19Ear40.lean -- STEP D3d: the LEFT piece P1 = (v_0, ..., v_t) of the split along the diagonal [v, x], x = v_t, is a SimpleLoop on Fin (t+1).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear39

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4
open Fin.NatCast

namespace Erdos634.Draft.LaczFormal4E

/-- Hypotheses of a diagonal split at the deepest vertex `x = v_t` of a nonempty ear. -/
structure SplitHyp {m : ℕ} (P : SimpleLoop (m + 3)) (t : ℕ) : Prop where
  hm : 1 ≤ m
  hA : 0 < oriP (VNL P (m + 2)) (VNL P 0) (VNL P 1)
  ht1 : 2 ≤ t
  ht2 : t ≤ m + 1
  hxT : ¬ OutTri (VNL P (m + 2)) (VNL P 0) (VNL P 1) (VNL P t)
  hmax : ∀ s : ℕ, 2 ≤ s → s ≤ m + 1 → OutTri (VNL P (m + 2)) (VNL P 0) (VNL P 1) (VNL P s) ∨
      oriP (VNL P 1) (VNL P (m + 2)) (VNL P s) ≤ oriP (VNL P 1) (VNL P (m + 2)) (VNL P t)

namespace SplitHyp
variable {m : ℕ} {P : SimpleLoop (m + 3)} {t : ℕ} (H : SplitHyp P t)
include H

theorem xu : VNL P t ≠ VNL P (m + 2) := fun h => by
  have := VNL_inj P H.hm t (m + 2) (by have := H.ht2; omega) (by omega) h; have := H.ht2; omega

theorem xw : VNL P t ≠ VNL P 1 := fun h => by
  have := VNL_inj P H.hm t 1 (by have := H.ht2; omega) (by omega) h; have := H.ht1; omega

theorem dI (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ m + 1) :
    ∀ z ∈ segment ℝ (VNL P i) (VNL P (i + 1)), z ∈ segment ℝ (VNL P 0) (VNL P t) → z = VNL P t :=
  diag_inter P H.hA t H.ht1 H.ht2 H.hxT H.xu H.xw H.hmax i hi1 hi2

theorem xpos : 0 < oriP (VNL P (m + 2)) (VNL P 0) (VNL P t) ∧ 0 < oriP (VNL P 0) (VNL P 1) (VNL P t) :=
  x_pos P H.hA t H.ht1 H.ht2 H.hxT H.xu H.xw

end SplitHyp

/-- sequence of the left piece -/
noncomputable def f1 {m : ℕ} (P : SimpleLoop (m + 3)) (t : ℕ) : ℕ → Plane := fun j => VNL P (j % (t + 1))

theorem f1_per {m : ℕ} (P : SimpleLoop (m + 3)) (t : ℕ) : Function.Periodic (f1 P t) (t + 1) := by
  intro j; unfold f1; rw [Nat.add_mod_right]

theorem f1_lt {m : ℕ} (P : SimpleLoop (m + 3)) (t j : ℕ) (h : j ≤ t) : f1 P t j = VNL P j := by
  unfold f1; rw [Nat.mod_eq_of_lt (by omega)]

theorem f1_t1 {m : ℕ} (P : SimpleLoop (m + 3)) (t : ℕ) : f1 P t (t + 1) = VNL P 0 := by
  unfold f1; rw [Nat.mod_self]

theorem f1_t2 {m : ℕ} (P : SimpleLoop (m + 3)) (t : ℕ) (ht : 1 ≤ t) : f1 P t (t + 2) = VNL P 1 := by
  unfold f1; rw [show t + 2 = 1 + (t + 1) by ring, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem x_not_mem {m : ℕ} (P : SimpleLoop (m + 3)) (t i : ℕ) (hi : i < m + 3) (ht : t < m + 3) (h1 : t ≠ i)
    (h2 : t ≠ (i + 1) % (m + 3)) (h3 : (t + 1) % (m + 3) ≠ i) :
    VNL P t ∉ segment ℝ (VNL P i) (VNL P (i + 1)) := fun h =>
  Set.disjoint_left.mp (disj_edgesL P i t hi ht h1 h2 h3 |>.symm) (left_mem_segment ℝ _ _) h

theorem P1_non {m : ℕ} {P : SimpleLoop (m + 3)} {t : ℕ} (H : SplitHyp P t) :
    ∀ i j, i + 2 ≤ j → j < t + 1 → ¬ (i = 0 ∧ j = t + 1 - 1) →
      Disjoint (segment ℝ (f1 P t i) (f1 P t (i + 1))) (segment ℝ (f1 P t j) (f1 P t (j + 1))) := by
  intro i j hij hj hnot
  have ht1 := H.ht1
  have ht2 := H.ht2
  by_cases hjt : j = t
  · subst hjt
    have hi0 : i ≠ 0 := fun h => hnot ⟨h, by omega⟩
    rw [f1_lt P j i (by omega), f1_lt P j (i + 1) (by omega), f1_lt P j j le_rfl, f1_t1]
    rw [Set.disjoint_left]
    intro z hz1 hz2
    rw [segment_symm] at hz2
    have hz := H.dI i (by omega) (by omega) z hz1 hz2
    subst hz
    exact x_not_mem P j i (by omega) (by omega) (by omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
      (by rw [Nat.mod_eq_of_lt (by omega)]; omega) hz1
  · rw [f1_lt P t i (by omega), f1_lt P t (i + 1) (by omega), f1_lt P t j (by omega), f1_lt P t (j + 1) (by omega)]
    exact disj_edgesL P i j (by omega) (by omega) (by omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
      (by rw [Nat.mod_eq_of_lt (by omega)]; omega)

theorem P1_adj {m : ℕ} {P : SimpleLoop (m + 3)} {t : ℕ} (H : SplitHyp P t) :
    ∀ i, i < t + 1 → segment ℝ (f1 P t i) (f1 P t (i + 1)) ∩ segment ℝ (f1 P t (i + 1)) (f1 P t (i + 2)) = {f1 P t (i + 1)} := by
  intro i hi
  have ht1 := H.ht1
  have ht2 := H.ht2
  by_cases h1 : i + 2 ≤ t
  · rw [f1_lt P t i (by omega), f1_lt P t (i + 1) (by omega), f1_lt P t (i + 2) h1]
    exact adj_edgesL P i
  by_cases h2 : i + 1 = t
  · obtain rfl : t = i + 1 := h2.symm
    rw [f1_lt P _ i (by omega), f1_lt P _ (i + 1) le_rfl, show i + 2 = i + 1 + 1 by rfl, f1_t1]
    ext z; constructor
    · rintro ⟨hz1, hz2⟩
      rw [segment_symm] at hz2
      exact H.dI i (by omega) (by omega) z hz1 hz2
    · intro hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
  · have hit : i = t := by omega
    subst hit
    rw [f1_lt P i i le_rfl, f1_t1, f1_t2 P i (by omega)]
    ext z; constructor
    · rintro ⟨hz1, hz2⟩
      rw [segment_symm] at hz1
      exact diag_first P i H.xpos.2 z hz2 hz1
    · intro hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩

/-- LEFT piece of the diagonal split. -/
noncomputable def P1 {m : ℕ} {P : SimpleLoop (m + 3)} {t : ℕ} (H : SplitHyp P t) : SimpleLoop (t + 1) :=
  seqLoop (by have := H.ht1; omega) (f1 P t) (f1_per P t) (P1_non H) (P1_adj H)

end Erdos634.Draft.LaczFormal4E
