import Erdos634.Draft.LaczFormalDM140Thm42C2

/-! Laczkovich DM 140 Thm 4.2, generated chunk (code/gen42/gen.py emptyC). NOTE, UNAUDITED.  Credit: Laczkovich, Beeson-Zhang. Register V22. -/

set_option maxHeartbeats 4000000
open Erdos634.Draft.LaczFormal4 (T3 Out)
namespace Erdos634.Draft.LaczFormal.T42A

theorem empty_2_C {a0 a1 a2 α β γ : ℝ} (hs : a0 + a1 + a2 = Real.pi) (hNC : ¬ (Rat' a0 ∧ Rat' a1 ∧ Rat' a2)) (n01 : a0 ≠ a1) (n02 : a0 ≠ a2) (n12 : a1 ≠ a2) (p0 : a0 ≠ Real.pi / 3) (p1 : a1 ≠ Real.pi / 3) (p2 : a2 ≠ Real.pi / 3)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi)
    (h : C2 a0 a1 a2 α β γ) : False := by
  obtain ⟨e1, t⟩ := h
  unfold Erdos634.Draft.LaczFormal4.T3 at t
  rcases t with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    first
      | (exact (by linarith : False).elim)
      | (exact (n01 (by linarith)).elim)
      | (exact (n02 (by linarith)).elim)
      | (exact (n12 (by linarith)).elim)
      | (exact (p0 (by linarith)).elim)
      | (exact (p1 (by linarith)).elim)
      | (exact (p2 (by linarith)).elim)

theorem empty_3_C {a0 a1 a2 α β γ : ℝ} (hs : a0 + a1 + a2 = Real.pi) (hNC : ¬ (Rat' a0 ∧ Rat' a1 ∧ Rat' a2)) (n01 : a0 ≠ a1) (n02 : a0 ≠ a2) (n12 : a1 ≠ a2) (p0 : a0 ≠ Real.pi / 3) (p1 : a1 ≠ Real.pi / 3) (p2 : a2 ≠ Real.pi / 3)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi)
    (h : C3 a0 a1 a2 α β γ) : False := by
  obtain ⟨e1, t⟩ := h
  unfold Erdos634.Draft.LaczFormal4.T3 at t
  rcases t with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    first
      | (exact (by linarith : False).elim)
      | (exact (n01 (by linarith)).elim)
      | (exact (n02 (by linarith)).elim)
      | (exact (n12 (by linarith)).elim)
      | (exact (p0 (by linarith)).elim)
      | (exact (p1 (by linarith)).elim)
      | (exact (p2 (by linarith)).elim)
      | (exact absurd (rat_all hs (1/3:ℚ) (1/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)

theorem empty_4_C {a0 a1 a2 α β γ : ℝ} (hs : a0 + a1 + a2 = Real.pi) (hNC : ¬ (Rat' a0 ∧ Rat' a1 ∧ Rat' a2)) (n01 : a0 ≠ a1) (n02 : a0 ≠ a2) (n12 : a1 ≠ a2) (p0 : a0 ≠ Real.pi / 3) (p1 : a1 ≠ Real.pi / 3) (p2 : a2 ≠ Real.pi / 3)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi)
    (h : C4 a0 a1 a2 α β γ) : False := by
  obtain ⟨e1, t⟩ := h
  unfold Erdos634.Draft.LaczFormal4.T3 at t
  rcases t with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    first
      | (exact (by linarith : False).elim)
      | (exact (n01 (by linarith)).elim)
      | (exact (n02 (by linarith)).elim)
      | (exact (n12 (by linarith)).elim)
      | (exact (p0 (by linarith)).elim)
      | (exact (p1 (by linarith)).elim)
      | (exact (p2 (by linarith)).elim)

theorem empty_5_C {a0 a1 a2 α β γ : ℝ} (hs : a0 + a1 + a2 = Real.pi) (hNC : ¬ (Rat' a0 ∧ Rat' a1 ∧ Rat' a2)) (n01 : a0 ≠ a1) (n02 : a0 ≠ a2) (n12 : a1 ≠ a2) (p0 : a0 ≠ Real.pi / 3) (p1 : a1 ≠ Real.pi / 3) (p2 : a2 ≠ Real.pi / 3)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi)
    (h : C5 a0 a1 a2 α β γ) : False := by
  obtain ⟨e1, e2, t⟩ := h
  unfold Erdos634.Draft.LaczFormal4.T3 at t
  rcases t with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    first
      | (exact (by linarith : False).elim)
      | (exact (n01 (by linarith)).elim)
      | (exact (n02 (by linarith)).elim)
      | (exact (n12 (by linarith)).elim)
      | (exact (p0 (by linarith)).elim)
      | (exact (p1 (by linarith)).elim)
      | (exact (p2 (by linarith)).elim)

theorem empty_6_C {a0 a1 a2 α β γ : ℝ} (hs : a0 + a1 + a2 = Real.pi) (hNC : ¬ (Rat' a0 ∧ Rat' a1 ∧ Rat' a2)) (n01 : a0 ≠ a1) (n02 : a0 ≠ a2) (n12 : a1 ≠ a2) (p0 : a0 ≠ Real.pi / 3) (p1 : a1 ≠ Real.pi / 3) (p2 : a2 ≠ Real.pi / 3)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi)
    (h : C6 a0 a1 a2 α β γ) : False := by
  obtain ⟨e1, e2, t⟩ := h
  unfold Erdos634.Draft.LaczFormal4.T3 at t
  rcases t with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    first
      | (exact (by linarith : False).elim)
      | (exact (n01 (by linarith)).elim)
      | (exact (n02 (by linarith)).elim)
      | (exact (n12 (by linarith)).elim)
      | (exact (p0 (by linarith)).elim)
      | (exact (p1 (by linarith)).elim)
      | (exact (p2 (by linarith)).elim)

theorem empty_8_C {a0 a1 a2 α β γ : ℝ} (hs : a0 + a1 + a2 = Real.pi) (hNC : ¬ (Rat' a0 ∧ Rat' a1 ∧ Rat' a2)) (n01 : a0 ≠ a1) (n02 : a0 ≠ a2) (n12 : a1 ≠ a2) (p0 : a0 ≠ Real.pi / 3) (p1 : a1 ≠ Real.pi / 3) (p2 : a2 ≠ Real.pi / 3)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi)
    (h : C8 a0 a1 a2 α β γ) : False := by
  obtain ⟨e1, e2, t⟩ := h
  unfold Erdos634.Draft.LaczFormal4.T3 at t
  rcases t with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    first
      | (exact (by linarith : False).elim)
      | (exact (n01 (by linarith)).elim)
      | (exact (n02 (by linarith)).elim)
      | (exact (n12 (by linarith)).elim)
      | (exact (p0 (by linarith)).elim)
      | (exact (p1 (by linarith)).elim)
      | (exact (p2 (by linarith)).elim)

theorem empty_10_C {a0 a1 a2 α β γ : ℝ} (hs : a0 + a1 + a2 = Real.pi) (hNC : ¬ (Rat' a0 ∧ Rat' a1 ∧ Rat' a2)) (n01 : a0 ≠ a1) (n02 : a0 ≠ a2) (n12 : a1 ≠ a2) (p0 : a0 ≠ Real.pi / 3) (p1 : a1 ≠ Real.pi / 3) (p2 : a2 ≠ Real.pi / 3)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi)
    (h : C10 a0 a1 a2 α β γ) : False := by
  obtain ⟨e1, t⟩ := h
  unfold Erdos634.Draft.LaczFormal4.T3 at t
  rcases t with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    first
      | (exact (by linarith : False).elim)
      | (exact (n01 (by linarith)).elim)
      | (exact (n02 (by linarith)).elim)
      | (exact (n12 (by linarith)).elim)
      | (exact (p0 (by linarith)).elim)
      | (exact (p1 (by linarith)).elim)
      | (exact (p2 (by linarith)).elim)

theorem empty_13_C {a0 a1 a2 α β γ : ℝ} (hs : a0 + a1 + a2 = Real.pi) (hNC : ¬ (Rat' a0 ∧ Rat' a1 ∧ Rat' a2)) (n01 : a0 ≠ a1) (n02 : a0 ≠ a2) (n12 : a1 ≠ a2) (p0 : a0 ≠ Real.pi / 3) (p1 : a1 ≠ Real.pi / 3) (p2 : a2 ≠ Real.pi / 3)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi)
    (h : C13 a0 a1 a2 α β γ) : False := by
  obtain ⟨e1, t⟩ := h
  unfold Erdos634.Draft.LaczFormal4.T3 at t
  rcases t with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    first
      | (exact (by linarith : False).elim)
      | (exact (n01 (by linarith)).elim)
      | (exact (n02 (by linarith)).elim)
      | (exact (n12 (by linarith)).elim)
      | (exact (p0 (by linarith)).elim)
      | (exact (p1 (by linarith)).elim)
      | (exact (p2 (by linarith)).elim)

theorem empty_14_C {a0 a1 a2 α β γ : ℝ} (hs : a0 + a1 + a2 = Real.pi) (hNC : ¬ (Rat' a0 ∧ Rat' a1 ∧ Rat' a2)) (n01 : a0 ≠ a1) (n02 : a0 ≠ a2) (n12 : a1 ≠ a2) (p0 : a0 ≠ Real.pi / 3) (p1 : a1 ≠ Real.pi / 3) (p2 : a2 ≠ Real.pi / 3)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi)
    (h : C14 a0 a1 a2 α β γ) : False := by
  obtain ⟨e1, t⟩ := h
  unfold Erdos634.Draft.LaczFormal4.T3 at t
  rcases t with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    first
      | (exact (by linarith : False).elim)
      | (exact (n01 (by linarith)).elim)
      | (exact (n02 (by linarith)).elim)
      | (exact (n12 (by linarith)).elim)
      | (exact (p0 (by linarith)).elim)
      | (exact (p1 (by linarith)).elim)
      | (exact (p2 (by linarith)).elim)

theorem empty_15_C {a0 a1 a2 α β γ : ℝ} (hs : a0 + a1 + a2 = Real.pi) (hNC : ¬ (Rat' a0 ∧ Rat' a1 ∧ Rat' a2)) (n01 : a0 ≠ a1) (n02 : a0 ≠ a2) (n12 : a1 ≠ a2) (p0 : a0 ≠ Real.pi / 3) (p1 : a1 ≠ Real.pi / 3) (p2 : a2 ≠ Real.pi / 3)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi)
    (h : C15 a0 a1 a2 α β γ) : False := by
  obtain ⟨e1, t⟩ := h
  unfold Erdos634.Draft.LaczFormal4.T3 at t
  rcases t with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    first
      | (exact (by linarith : False).elim)
      | (exact (n01 (by linarith)).elim)
      | (exact (n02 (by linarith)).elim)
      | (exact (n12 (by linarith)).elim)
      | (exact (p0 (by linarith)).elim)
      | (exact (p1 (by linarith)).elim)
      | (exact (p2 (by linarith)).elim)
      | (exact absurd (rat_all hs (1/3:ℚ) (1/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)

end Erdos634.Draft.LaczFormal.T42A
