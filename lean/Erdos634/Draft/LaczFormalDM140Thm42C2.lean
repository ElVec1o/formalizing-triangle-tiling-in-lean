import Erdos634.Draft.LaczFormalDM140Thm42C1

/-! Laczkovich DM 140 Thm 4.2, generated chunk (code/gen42/gen.py emptyB). NOTE, UNAUDITED.  Credit: Laczkovich, Beeson-Zhang. Register V22. -/

set_option maxHeartbeats 4000000
open Erdos634.Draft.LaczFormal4 (T3 Out)
namespace Erdos634.Draft.LaczFormal.T42A

theorem empty_2_B {a0 a1 a2 α β γ : ℝ} (hs : a0 + a1 + a2 = Real.pi) (hNC : ¬ (Rat' a0 ∧ Rat' a1 ∧ Rat' a2)) (n01 : a0 ≠ a1) (n02 : a0 ≠ a2) (n12 : a1 ≠ a2) (hpi : a0 = Real.pi / 3 ∨ a1 = Real.pi / 3 ∨ a2 = Real.pi / 3)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi)
    (h : C2 a0 a1 a2 α β γ) : False := by
  obtain ⟨e1, t⟩ := h
  unfold Erdos634.Draft.LaczFormal4.T3 at t
  rcases hpi with e | e | e <;> rcases t with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    first
      | (exact (by linarith : False).elim)
      | (exact (n01 (by linarith)).elim)
      | (exact (n02 (by linarith)).elim)
      | (exact (n12 (by linarith)).elim)
      | (exact absurd (rat_all hs (1/3:ℚ) (1/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)

theorem empty_3_B {a0 a1 a2 α β γ : ℝ} (hs : a0 + a1 + a2 = Real.pi) (hNC : ¬ (Rat' a0 ∧ Rat' a1 ∧ Rat' a2)) (n01 : a0 ≠ a1) (n02 : a0 ≠ a2) (n12 : a1 ≠ a2) (hpi : a0 = Real.pi / 3 ∨ a1 = Real.pi / 3 ∨ a2 = Real.pi / 3)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi)
    (h : C3 a0 a1 a2 α β γ) : False := by
  obtain ⟨e1, t⟩ := h
  unfold Erdos634.Draft.LaczFormal4.T3 at t
  rcases hpi with e | e | e <;> rcases t with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    first
      | (exact (by linarith : False).elim)
      | (exact (n01 (by linarith)).elim)
      | (exact (n02 (by linarith)).elim)
      | (exact (n12 (by linarith)).elim)
      | (exact absurd (rat_all hs (1/3:ℚ) (1/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)

theorem empty_4_B {a0 a1 a2 α β γ : ℝ} (hs : a0 + a1 + a2 = Real.pi) (hNC : ¬ (Rat' a0 ∧ Rat' a1 ∧ Rat' a2)) (n01 : a0 ≠ a1) (n02 : a0 ≠ a2) (n12 : a1 ≠ a2) (hpi : a0 = Real.pi / 3 ∨ a1 = Real.pi / 3 ∨ a2 = Real.pi / 3)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi)
    (h : C4 a0 a1 a2 α β γ) : False := by
  obtain ⟨e1, t⟩ := h
  unfold Erdos634.Draft.LaczFormal4.T3 at t
  rcases hpi with e | e | e <;> rcases t with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    first
      | (exact (by linarith : False).elim)
      | (exact (n01 (by linarith)).elim)
      | (exact (n02 (by linarith)).elim)
      | (exact (n12 (by linarith)).elim)
      | (exact absurd (rat_all hs (1/3:ℚ) (1/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)

theorem empty_5_B {a0 a1 a2 α β γ : ℝ} (hs : a0 + a1 + a2 = Real.pi) (hNC : ¬ (Rat' a0 ∧ Rat' a1 ∧ Rat' a2)) (n01 : a0 ≠ a1) (n02 : a0 ≠ a2) (n12 : a1 ≠ a2) (hpi : a0 = Real.pi / 3 ∨ a1 = Real.pi / 3 ∨ a2 = Real.pi / 3)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi)
    (h : C5 a0 a1 a2 α β γ) : False := by
  obtain ⟨e1, e2, t⟩ := h
  unfold Erdos634.Draft.LaczFormal4.T3 at t
  rcases hpi with e | e | e <;> rcases t with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    first
      | (exact (by linarith : False).elim)
      | (exact (n01 (by linarith)).elim)
      | (exact (n02 (by linarith)).elim)
      | (exact (n12 (by linarith)).elim)
      | (exact absurd (rat_all hs (1/3:ℚ) (1/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)

theorem empty_6_B {a0 a1 a2 α β γ : ℝ} (hs : a0 + a1 + a2 = Real.pi) (hNC : ¬ (Rat' a0 ∧ Rat' a1 ∧ Rat' a2)) (n01 : a0 ≠ a1) (n02 : a0 ≠ a2) (n12 : a1 ≠ a2) (hpi : a0 = Real.pi / 3 ∨ a1 = Real.pi / 3 ∨ a2 = Real.pi / 3)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi)
    (h : C6 a0 a1 a2 α β γ) : False := by
  obtain ⟨e1, e2, t⟩ := h
  unfold Erdos634.Draft.LaczFormal4.T3 at t
  rcases hpi with e | e | e <;> rcases t with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    first
      | (exact (by linarith : False).elim)
      | (exact (n01 (by linarith)).elim)
      | (exact (n02 (by linarith)).elim)
      | (exact (n12 (by linarith)).elim)
      | (exact absurd (rat_all hs (1/3:ℚ) (1/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)

theorem empty_7_B {a0 a1 a2 α β γ : ℝ} (hs : a0 + a1 + a2 = Real.pi) (hNC : ¬ (Rat' a0 ∧ Rat' a1 ∧ Rat' a2)) (n01 : a0 ≠ a1) (n02 : a0 ≠ a2) (n12 : a1 ≠ a2) (hpi : a0 = Real.pi / 3 ∨ a1 = Real.pi / 3 ∨ a2 = Real.pi / 3)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi)
    (h : C7 a0 a1 a2 α β γ) : False := by
  obtain ⟨e1, e2, t⟩ := h
  unfold Erdos634.Draft.LaczFormal4.T3 at t
  rcases hpi with e | e | e <;> rcases t with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    first
      | (exact (by linarith : False).elim)
      | (exact (n01 (by linarith)).elim)
      | (exact (n02 (by linarith)).elim)
      | (exact (n12 (by linarith)).elim)
      | (exact absurd (rat_all hs (0:ℚ) (1/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (0:ℚ) (2/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/6:ℚ) (1/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/6:ℚ) (1/2:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (2/9:ℚ) (1/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (2/9:ℚ) (4/9:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/3:ℚ) (0:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/3:ℚ) (1/6:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/3:ℚ) (2/9:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/3:ℚ) (4/9:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/3:ℚ) (1/2:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/3:ℚ) (2/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (4/9:ℚ) (2/9:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (4/9:ℚ) (1/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/2:ℚ) (1/6:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/2:ℚ) (1/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (2/3:ℚ) (0:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (2/3:ℚ) (1/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)

theorem empty_8_B {a0 a1 a2 α β γ : ℝ} (hs : a0 + a1 + a2 = Real.pi) (hNC : ¬ (Rat' a0 ∧ Rat' a1 ∧ Rat' a2)) (n01 : a0 ≠ a1) (n02 : a0 ≠ a2) (n12 : a1 ≠ a2) (hpi : a0 = Real.pi / 3 ∨ a1 = Real.pi / 3 ∨ a2 = Real.pi / 3)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi)
    (h : C8 a0 a1 a2 α β γ) : False := by
  obtain ⟨e1, e2, t⟩ := h
  unfold Erdos634.Draft.LaczFormal4.T3 at t
  rcases hpi with e | e | e <;> rcases t with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    first
      | (exact (by linarith : False).elim)
      | (exact (n01 (by linarith)).elim)
      | (exact (n02 (by linarith)).elim)
      | (exact (n12 (by linarith)).elim)
      | (exact absurd (rat_all hs (1/3:ℚ) (1/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)

theorem empty_9_B {a0 a1 a2 α β γ : ℝ} (hs : a0 + a1 + a2 = Real.pi) (hNC : ¬ (Rat' a0 ∧ Rat' a1 ∧ Rat' a2)) (n01 : a0 ≠ a1) (n02 : a0 ≠ a2) (n12 : a1 ≠ a2) (hpi : a0 = Real.pi / 3 ∨ a1 = Real.pi / 3 ∨ a2 = Real.pi / 3)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi)
    (h : C9 a0 a1 a2 α β γ) : False := by
  obtain ⟨e1, e2, t⟩ := h
  unfold Erdos634.Draft.LaczFormal4.T3 at t
  rcases hpi with e | e | e <;> rcases t with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    first
      | (exact (by linarith : False).elim)
      | (exact (n01 (by linarith)).elim)
      | (exact (n02 (by linarith)).elim)
      | (exact (n12 (by linarith)).elim)
      | (exact absurd (rat_all hs (0:ℚ) (1/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (0:ℚ) (2/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (2/9:ℚ) (1/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (2/9:ℚ) (4/9:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/4:ℚ) (1/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/4:ℚ) (5/12:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/3:ℚ) (0:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/3:ℚ) (2/9:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/3:ℚ) (1/4:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/3:ℚ) (5/12:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/3:ℚ) (4/9:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/3:ℚ) (2/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (5/12:ℚ) (1/4:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (5/12:ℚ) (1/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (4/9:ℚ) (2/9:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (4/9:ℚ) (1/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (2/3:ℚ) (0:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (2/3:ℚ) (1/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)

theorem empty_10_B {a0 a1 a2 α β γ : ℝ} (hs : a0 + a1 + a2 = Real.pi) (hNC : ¬ (Rat' a0 ∧ Rat' a1 ∧ Rat' a2)) (n01 : a0 ≠ a1) (n02 : a0 ≠ a2) (n12 : a1 ≠ a2) (hpi : a0 = Real.pi / 3 ∨ a1 = Real.pi / 3 ∨ a2 = Real.pi / 3)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi)
    (h : C10 a0 a1 a2 α β γ) : False := by
  obtain ⟨e1, t⟩ := h
  unfold Erdos634.Draft.LaczFormal4.T3 at t
  rcases hpi with e | e | e <;> rcases t with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    first
      | (exact (by linarith : False).elim)
      | (exact (n01 (by linarith)).elim)
      | (exact (n02 (by linarith)).elim)
      | (exact (n12 (by linarith)).elim)
      | (exact absurd (rat_all hs (1/3:ℚ) (1/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)

theorem empty_11_B {a0 a1 a2 α β γ : ℝ} (hs : a0 + a1 + a2 = Real.pi) (hNC : ¬ (Rat' a0 ∧ Rat' a1 ∧ Rat' a2)) (n01 : a0 ≠ a1) (n02 : a0 ≠ a2) (n12 : a1 ≠ a2) (hpi : a0 = Real.pi / 3 ∨ a1 = Real.pi / 3 ∨ a2 = Real.pi / 3)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi)
    (h : C11 a0 a1 a2 α β γ) : False := by
  obtain ⟨e1, t⟩ := h
  unfold Erdos634.Draft.LaczFormal4.T3 at t
  rcases hpi with e | e | e <;> rcases t with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    first
      | (exact (by linarith : False).elim)
      | (exact (n01 (by linarith)).elim)
      | (exact (n02 (by linarith)).elim)
      | (exact (n12 (by linarith)).elim)
      | (exact absurd (rat_all hs (0:ℚ) (1/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (0:ℚ) (2/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/6:ℚ) (1/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/6:ℚ) (1/2:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (2/9:ℚ) (1/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (2/9:ℚ) (4/9:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/3:ℚ) (0:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/3:ℚ) (1/6:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/3:ℚ) (2/9:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/3:ℚ) (4/9:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/3:ℚ) (1/2:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/3:ℚ) (2/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (4/9:ℚ) (2/9:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (4/9:ℚ) (1/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/2:ℚ) (1/6:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/2:ℚ) (1/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (2/3:ℚ) (0:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (2/3:ℚ) (1/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)

theorem empty_12_B {a0 a1 a2 α β γ : ℝ} (hs : a0 + a1 + a2 = Real.pi) (hNC : ¬ (Rat' a0 ∧ Rat' a1 ∧ Rat' a2)) (n01 : a0 ≠ a1) (n02 : a0 ≠ a2) (n12 : a1 ≠ a2) (hpi : a0 = Real.pi / 3 ∨ a1 = Real.pi / 3 ∨ a2 = Real.pi / 3)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi)
    (h : C12 a0 a1 a2 α β γ) : False := by
  obtain ⟨e1, t⟩ := h
  unfold Erdos634.Draft.LaczFormal4.T3 at t
  rcases hpi with e | e | e <;> rcases t with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    first
      | (exact (by linarith : False).elim)
      | (exact (n01 (by linarith)).elim)
      | (exact (n02 (by linarith)).elim)
      | (exact (n12 (by linarith)).elim)
      | (exact absurd (rat_all hs (0:ℚ) (1/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (0:ℚ) (2/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/6:ℚ) (1/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/6:ℚ) (1/2:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/3:ℚ) (0:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/3:ℚ) (1/6:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/3:ℚ) (1/2:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/3:ℚ) (2/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/2:ℚ) (1/6:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/2:ℚ) (1/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (2/3:ℚ) (0:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (2/3:ℚ) (1/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)

theorem empty_15_B {a0 a1 a2 α β γ : ℝ} (hs : a0 + a1 + a2 = Real.pi) (hNC : ¬ (Rat' a0 ∧ Rat' a1 ∧ Rat' a2)) (n01 : a0 ≠ a1) (n02 : a0 ≠ a2) (n12 : a1 ≠ a2) (hpi : a0 = Real.pi / 3 ∨ a1 = Real.pi / 3 ∨ a2 = Real.pi / 3)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi)
    (h : C15 a0 a1 a2 α β γ) : False := by
  obtain ⟨e1, t⟩ := h
  unfold Erdos634.Draft.LaczFormal4.T3 at t
  rcases hpi with e | e | e <;> rcases t with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    first
      | (exact (by linarith : False).elim)
      | (exact (n01 (by linarith)).elim)
      | (exact (n02 (by linarith)).elim)
      | (exact (n12 (by linarith)).elim)
      | (exact absurd (rat_all hs (1/3:ℚ) (1/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)

end Erdos634.Draft.LaczFormal.T42A
