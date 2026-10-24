-- Draft/LaczFormalDCG19Ear41.lean -- STEP D3e: the RIGHT piece P2 = (v_t, v_{t+1}, ..., v_{m+2}, v_0) of the split along [v, x] is a SimpleLoop on Fin (r+1), r = m+3-t (so t + r = m+3).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear40

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4
open Fin.NatCast

namespace Erdos634.Draft.LaczFormal4E

noncomputable def f2 {m : ℕ} (P : SimpleLoop (m + 3)) (t r : ℕ) : ℕ → Plane := fun j => VNL P (t + j % (r + 1))

theorem f2_per {m : ℕ} (P : SimpleLoop (m + 3)) (t r : ℕ) : Function.Periodic (f2 P t r) (r + 1) := by
  intro j; unfold f2; rw [Nat.add_mod_right]

theorem f2_lt {m : ℕ} (P : SimpleLoop (m + 3)) (t r j : ℕ) (h : j ≤ r) : f2 P t r j = VNL P (t + j) := by
  unfold f2; rw [Nat.mod_eq_of_lt (by omega)]

theorem f2_r1 {m : ℕ} (P : SimpleLoop (m + 3)) (t r : ℕ) : f2 P t r (r + 1) = VNL P t := by
  unfold f2; rw [Nat.mod_self]; rfl

theorem f2_r2 {m : ℕ} (P : SimpleLoop (m + 3)) (t r : ℕ) (hr : 1 ≤ r) : f2 P t r (r + 2) = VNL P (t + 1) := by
  unfold f2; rw [show r + 2 = 1 + (r + 1) by ring, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem VNL_m3 {m : ℕ} (P : SimpleLoop (m + 3)) : VNL P (m + 3) = VNL P 0 := by
  rw [VN_wrapL, VN_zeroL]

theorem P2_non {m : ℕ} {P : SimpleLoop (m + 3)} {t : ℕ} (H : SplitHyp P t) (r : ℕ) (hr : t + r = m + 3) :
    ∀ i j, i + 2 ≤ j → j < r + 1 → ¬ (i = 0 ∧ j = r + 1 - 1) →
      Disjoint (segment ℝ (f2 P t r i) (f2 P t r (i + 1))) (segment ℝ (f2 P t r j) (f2 P t r (j + 1))) := by
  intro i j hij hj hnot
  have ht1 := H.ht1
  have ht2 := H.ht2
  by_cases hjr : j = r
  · subst hjr
    have hi0 : i ≠ 0 := fun h => hnot ⟨h, by omega⟩
    have hv : f2 P t j j = VNL P 0 := by rw [f2_lt P t j j le_rfl, show t + j = m + 3 by omega, VNL_m3]
    rw [f2_lt P t j i (by omega), f2_lt P t j (i + 1) (by omega), hv, f2_r1]
    rw [Set.disjoint_left]
    intro z hz1 hz2
    have hz := H.dI (t + i) (by omega) (by omega) z hz1 hz2
    subst hz
    -- x lies on e_{t-1} and e_{t-1} is disjoint from e_{t+i}
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    have hd := disj_edgesL P s (s + 1 + i) (by omega) (by omega) (by omega)
      (by rw [Nat.mod_eq_of_lt (by omega)]; omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    exact Set.disjoint_left.mp hd (right_mem_segment ℝ _ _) hz1
  · rw [f2_lt P t r i (by omega), f2_lt P t r (i + 1) (by omega), f2_lt P t r j (by omega), f2_lt P t r (j + 1) (by omega)]
    have := disj_edgesL P (t + i) (t + j) (by omega) (by omega) (by omega)
      (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
      (by
        by_cases hh : t + j + 1 = m + 3
        · rw [hh, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega)
    simpa [show t + (i + 1) = t + i + 1 by ring, show t + (j + 1) = t + j + 1 by ring] using this

theorem P2_adj {m : ℕ} {P : SimpleLoop (m + 3)} {t : ℕ} (H : SplitHyp P t) (r : ℕ) (hr : t + r = m + 3) :
    ∀ i, i < r + 1 → segment ℝ (f2 P t r i) (f2 P t r (i + 1)) ∩ segment ℝ (f2 P t r (i + 1)) (f2 P t r (i + 2)) = {f2 P t r (i + 1)} := by
  intro i hi
  have ht1 := H.ht1
  have ht2 := H.ht2
  by_cases h1 : i + 2 ≤ r
  · rw [f2_lt P t r i (by omega), f2_lt P t r (i + 1) (by omega), f2_lt P t r (i + 2) h1]
    simpa [show t + (i + 1) = t + i + 1 by ring, show t + (i + 2) = t + i + 2 by ring] using adj_edgesL P (t + i)
  by_cases h2 : i + 1 = r
  · obtain rfl : r = i + 1 := h2.symm
    rw [f2_lt P t _ i (by omega), f2_lt P t _ (i + 1) le_rfl, show i + 2 = i + 1 + 1 by rfl, f2_r1]
    have hv : VNL P (t + (i + 1)) = VNL P 0 := by rw [show t + (i + 1) = m + 3 by omega, VNL_m3]
    rw [hv]
    have hu : VNL P (t + i) = VNL P (m + 2) := by rw [show t + i = m + 2 by omega]
    rw [hu]
    ext z; constructor
    · rintro ⟨hz1, hz2⟩
      exact diag_last P t H.xpos.1 z hz1 hz2
    · intro hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
  · have hit : i = r := by omega
    subst hit
    have hv : f2 P t i i = VNL P 0 := by rw [f2_lt P t i i le_rfl, show t + i = m + 3 by omega, VNL_m3]
    rw [hv, f2_r1, f2_r2 P t i (by omega)]
    ext z; constructor
    · rintro ⟨hz1, hz2⟩
      exact H.dI t (by omega) (by omega) z hz2 hz1
    · intro hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩

noncomputable def P2 {m : ℕ} {P : SimpleLoop (m + 3)} {t : ℕ} (H : SplitHyp P t) (r : ℕ) (hr : t + r = m + 3) : SimpleLoop (r + 1) :=
  seqLoop (by have := H.ht2; omega) (f2 P t r) (f2_per P t r) (P2_non H r hr) (P2_adj H r hr)

end Erdos634.Draft.LaczFormal4E
