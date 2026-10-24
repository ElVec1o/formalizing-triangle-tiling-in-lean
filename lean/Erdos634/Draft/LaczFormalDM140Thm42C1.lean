import Erdos634.Draft.LaczFormalDM140Thm42B2

/-! Laczkovich DM 140 Thm 4.2, generated chunk (code/gen42/gen.py emptyA). NOTE, UNAUDITED.  Credit: Laczkovich, Beeson-Zhang. Register V22. -/

set_option maxHeartbeats 4000000
open Erdos634.Draft.LaczFormal4 (T3 Out)
namespace Erdos634.Draft.LaczFormal.T42A

theorem empty_3_A {a0 a1 a2 α β γ : ℝ} (hs : a0 + a1 + a2 = Real.pi) (hNC : ¬ (Rat' a0 ∧ Rat' a1 ∧ Rat' a2)) (hiso : a0 = a1 ∨ a0 = a2 ∨ a1 = a2)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi)
    (h : C3 a0 a1 a2 α β γ) : False := by
  obtain ⟨e1, t⟩ := h
  unfold Erdos634.Draft.LaczFormal4.T3 at t
  rcases hiso with e | e | e <;> rcases t with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    first
      | (exact (by linarith : False).elim)
      | (exact absurd (rat_all hs (1/3:ℚ) (1/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)

theorem empty_7_A {a0 a1 a2 α β γ : ℝ} (hs : a0 + a1 + a2 = Real.pi) (hNC : ¬ (Rat' a0 ∧ Rat' a1 ∧ Rat' a2)) (hiso : a0 = a1 ∨ a0 = a2 ∨ a1 = a2)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi)
    (h : C7 a0 a1 a2 α β γ) : False := by
  obtain ⟨e1, e2, t⟩ := h
  unfold Erdos634.Draft.LaczFormal4.T3 at t
  rcases hiso with e | e | e <;> rcases t with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    first
      | (exact (by linarith : False).elim)
      | (exact absurd (rat_all hs (0:ℚ) (0:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (0:ℚ) (1:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/5:ℚ) (2/5:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/4:ℚ) (1/4:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/4:ℚ) (1/2:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (2/5:ℚ) (1/5:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (2/5:ℚ) (2/5:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/2:ℚ) (1/4:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1:ℚ) (0:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)

theorem empty_9_A {a0 a1 a2 α β γ : ℝ} (hs : a0 + a1 + a2 = Real.pi) (hNC : ¬ (Rat' a0 ∧ Rat' a1 ∧ Rat' a2)) (hiso : a0 = a1 ∨ a0 = a2 ∨ a1 = a2)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi)
    (h : C9 a0 a1 a2 α β γ) : False := by
  obtain ⟨e1, e2, t⟩ := h
  unfold Erdos634.Draft.LaczFormal4.T3 at t
  rcases hiso with e | e | e <;> rcases t with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    first
      | (exact (by linarith : False).elim)
      | (exact absurd (rat_all hs (0:ℚ) (1/2:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/5:ℚ) (2/5:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (2/7:ℚ) (2/7:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (2/7:ℚ) (3/7:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (2/5:ℚ) (1/5:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (2/5:ℚ) (2/5:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (3/7:ℚ) (2/7:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/2:ℚ) (0:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/2:ℚ) (1/2:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)

theorem empty_11_A {a0 a1 a2 α β γ : ℝ} (hs : a0 + a1 + a2 = Real.pi) (hNC : ¬ (Rat' a0 ∧ Rat' a1 ∧ Rat' a2)) (hiso : a0 = a1 ∨ a0 = a2 ∨ a1 = a2)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi)
    (h : C11 a0 a1 a2 α β γ) : False := by
  obtain ⟨e1, t⟩ := h
  unfold Erdos634.Draft.LaczFormal4.T3 at t
  rcases hiso with e | e | e <;> rcases t with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    first
      | (exact (by linarith : False).elim)
      | (exact absurd (rat_all hs (0:ℚ) (0:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (0:ℚ) (1:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/5:ℚ) (2/5:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/4:ℚ) (1/4:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/4:ℚ) (1/2:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (2/5:ℚ) (1/5:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (2/5:ℚ) (2/5:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/2:ℚ) (1/4:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1:ℚ) (0:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)

theorem empty_12_A {a0 a1 a2 α β γ : ℝ} (hs : a0 + a1 + a2 = Real.pi) (hNC : ¬ (Rat' a0 ∧ Rat' a1 ∧ Rat' a2)) (hiso : a0 = a1 ∨ a0 = a2 ∨ a1 = a2)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi)
    (h : C12 a0 a1 a2 α β γ) : False := by
  obtain ⟨e1, t⟩ := h
  unfold Erdos634.Draft.LaczFormal4.T3 at t
  rcases hiso with e | e | e <;> rcases t with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    first
      | (exact (by linarith : False).elim)
      | (exact absurd (rat_all hs (1/9:ℚ) (4/9:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (2/9:ℚ) (2/9:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (2/9:ℚ) (5/9:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (4/9:ℚ) (1/9:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (4/9:ℚ) (4/9:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (5/9:ℚ) (2/9:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)

theorem empty_13_A {a0 a1 a2 α β γ : ℝ} (hs : a0 + a1 + a2 = Real.pi) (hNC : ¬ (Rat' a0 ∧ Rat' a1 ∧ Rat' a2)) (hiso : a0 = a1 ∨ a0 = a2 ∨ a1 = a2)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi)
    (h : C13 a0 a1 a2 α β γ) : False := by
  obtain ⟨e1, t⟩ := h
  unfold Erdos634.Draft.LaczFormal4.T3 at t
  rcases hiso with e | e | e <;> rcases t with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    first
      | (exact (by linarith : False).elim)
      | (exact absurd (rat_all hs (1/3:ℚ) (1/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)

theorem empty_14_A {a0 a1 a2 α β γ : ℝ} (hs : a0 + a1 + a2 = Real.pi) (hNC : ¬ (Rat' a0 ∧ Rat' a1 ∧ Rat' a2)) (hiso : a0 = a1 ∨ a0 = a2 ∨ a1 = a2)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi)
    (h : C14 a0 a1 a2 α β γ) : False := by
  obtain ⟨e1, t⟩ := h
  unfold Erdos634.Draft.LaczFormal4.T3 at t
  rcases hiso with e | e | e <;> rcases t with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    first
      | (exact (by linarith : False).elim)
      | (exact absurd (rat_all hs (1/3:ℚ) (1/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)

theorem empty_15_A {a0 a1 a2 α β γ : ℝ} (hs : a0 + a1 + a2 = Real.pi) (hNC : ¬ (Rat' a0 ∧ Rat' a1 ∧ Rat' a2)) (hiso : a0 = a1 ∨ a0 = a2 ∨ a1 = a2)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi)
    (h : C15 a0 a1 a2 α β γ) : False := by
  obtain ⟨e1, t⟩ := h
  unfold Erdos634.Draft.LaczFormal4.T3 at t
  rcases hiso with e | e | e <;> rcases t with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    first
      | (exact (by linarith : False).elim)
      | (exact absurd (rat_all hs (1/3:ℚ) (1/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)

theorem excl_5_8 {a0 a1 a2 α β γ α' β' γ' : ℝ} (hs : a0 + a1 + a2 = Real.pi) (hNC : ¬ (Rat' a0 ∧ Rat' a1 ∧ Rat' a2)) (hiso : a0 = a1 ∨ a0 = a2 ∨ a1 = a2)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi) (hα' : 0 < α') (hβ' : 0 < β') (hγ' : 0 < γ') (hsum' : α' + β' + γ' = Real.pi)
    (h : C5 a0 a1 a2 α β γ) (h' : C8 a0 a1 a2 α' β' γ') : False := by
  obtain ⟨e1, e2, t⟩ := h
  obtain ⟨e1', e2', t'⟩ := h'
  unfold Erdos634.Draft.LaczFormal4.T3 at t t'
  rcases hiso with e | e | e <;> rcases t with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> rcases t' with ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ <;>
    first
      | (exact (by linarith : False).elim)
      | (exact absurd (rat_all hs (1/3:ℚ) (1/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)

end Erdos634.Draft.LaczFormal.T42A
