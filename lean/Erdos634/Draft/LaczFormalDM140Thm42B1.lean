import Erdos634.Draft.LaczFormalDM140Thm42A

/-! Laczkovich DM 140 Thm 4.2, generated chunk (code/gen42/gen.py injA). NOTE, UNAUDITED.  Credit: Laczkovich, Beeson-Zhang. Register V22. -/

set_option maxHeartbeats 4000000
open Erdos634.Draft.LaczFormal4 (T3 Out)
namespace Erdos634.Draft.LaczFormal.T42A

theorem inj_2 {a0 a1 a2 α β γ α' β' γ' : ℝ} (hs : a0 + a1 + a2 = Real.pi) (hNC : ¬ (Rat' a0 ∧ Rat' a1 ∧ Rat' a2)) 
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi) (hα' : 0 < α') (hβ' : 0 < β') (hγ' : 0 < γ') (hsum' : α' + β' + γ' = Real.pi)
    (h : C2 a0 a1 a2 α β γ) (h' : C2 a0 a1 a2 α' β' γ') :
    α = α' ∧ β = β' ∧ γ = γ' := by
  obtain ⟨e1, t⟩ := h
  obtain ⟨e1', t'⟩ := h'
  unfold Erdos634.Draft.LaczFormal4.T3 at t t'
  rcases t with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> rcases t' with ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ <;>
    first
      | (exact ⟨by linarith, by linarith, by linarith⟩)
      | (exact (by linarith : False).elim)
      | (exact absurd (rat_all hs (1/3:ℚ) (1/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)

theorem inj_4 {a0 a1 a2 α β γ α' β' γ' : ℝ} (hs : a0 + a1 + a2 = Real.pi) (hNC : ¬ (Rat' a0 ∧ Rat' a1 ∧ Rat' a2)) 
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi) (hα' : 0 < α') (hβ' : 0 < β') (hγ' : 0 < γ') (hsum' : α' + β' + γ' = Real.pi)
    (h : C4 a0 a1 a2 α β γ) (h' : C4 a0 a1 a2 α' β' γ') :
    α = α' ∧ β = β' ∧ γ = γ' := by
  obtain ⟨e1, t⟩ := h
  obtain ⟨e1', t'⟩ := h'
  unfold Erdos634.Draft.LaczFormal4.T3 at t t'
  rcases t with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> rcases t' with ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ <;>
    first
      | (exact ⟨by linarith, by linarith, by linarith⟩)
      | (exact (by linarith : False).elim)
      | (exact absurd (rat_all hs (1/3:ℚ) (1/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)

theorem inj_6 {a0 a1 a2 α β γ α' β' γ' : ℝ} (hs : a0 + a1 + a2 = Real.pi) (hNC : ¬ (Rat' a0 ∧ Rat' a1 ∧ Rat' a2)) 
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi) (hα' : 0 < α') (hβ' : 0 < β') (hγ' : 0 < γ') (hsum' : α' + β' + γ' = Real.pi)
    (h : C6 a0 a1 a2 α β γ) (h' : C6 a0 a1 a2 α' β' γ') :
    α = α' ∧ β = β' ∧ γ = γ' := by
  obtain ⟨e1, e2, t⟩ := h
  obtain ⟨e1', e2', t'⟩ := h'
  unfold Erdos634.Draft.LaczFormal4.T3 at t t'
  rcases t with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> rcases t' with ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ <;>
    first
      | (exact ⟨by linarith, by linarith, by linarith⟩)
      | (exact (by linarith : False).elim)
      | (exact absurd (rat_all hs (1/3:ℚ) (1/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)

theorem inj_10 {a0 a1 a2 α β γ α' β' γ' : ℝ} (hs : a0 + a1 + a2 = Real.pi) (hNC : ¬ (Rat' a0 ∧ Rat' a1 ∧ Rat' a2)) 
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi) (hα' : 0 < α') (hβ' : 0 < β') (hγ' : 0 < γ') (hsum' : α' + β' + γ' = Real.pi)
    (h : C10 a0 a1 a2 α β γ) (h' : C10 a0 a1 a2 α' β' γ') :
    α = α' ∧ β = β' ∧ γ = γ' := by
  obtain ⟨e1, t⟩ := h
  obtain ⟨e1', t'⟩ := h'
  unfold Erdos634.Draft.LaczFormal4.T3 at t t'
  rcases t with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> rcases t' with ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ <;>
    first
      | (exact ⟨by linarith, by linarith, by linarith⟩)
      | (exact (by linarith : False).elim)
      | (exact absurd (rat_all hs (1/3:ℚ) (1/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)

theorem inj_5 {a0 a1 a2 α β γ α' β' γ' : ℝ} (hs : a0 + a1 + a2 = Real.pi) (hNC : ¬ (Rat' a0 ∧ Rat' a1 ∧ Rat' a2)) 
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi) (hα' : 0 < α') (hβ' : 0 < β') (hγ' : 0 < γ') (hsum' : α' + β' + γ' = Real.pi)
    (h : C5 a0 a1 a2 α β γ) (h' : C5 a0 a1 a2 α' β' γ') :
    α = α' ∧ β = β' ∧ γ = γ' := by
  obtain ⟨e1, e2, t⟩ := h
  obtain ⟨e1', e2', t'⟩ := h'
  unfold Erdos634.Draft.LaczFormal4.T3 at t t'
  rcases t with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> rcases t' with ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ <;>
    first
      | (exact ⟨by linarith, by linarith, by linarith⟩)
      | (exact (by linarith : False).elim)
      | (exact absurd (rat_all hs (1/3:ℚ) (1/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)

theorem inj_8 {a0 a1 a2 α β γ α' β' γ' : ℝ} (hs : a0 + a1 + a2 = Real.pi) (hNC : ¬ (Rat' a0 ∧ Rat' a1 ∧ Rat' a2)) 
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi) (hα' : 0 < α') (hβ' : 0 < β') (hγ' : 0 < γ') (hsum' : α' + β' + γ' = Real.pi)
    (h : C8 a0 a1 a2 α β γ) (h' : C8 a0 a1 a2 α' β' γ') :
    α = α' ∧ β = β' ∧ γ = γ' := by
  obtain ⟨e1, e2, t⟩ := h
  obtain ⟨e1', e2', t'⟩ := h'
  unfold Erdos634.Draft.LaczFormal4.T3 at t t'
  rcases t with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> rcases t' with ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ <;>
    first
      | (exact ⟨by linarith, by linarith, by linarith⟩)
      | (exact (by linarith : False).elim)
      | (exact absurd (rat_all hs (1/3:ℚ) (1/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)

end Erdos634.Draft.LaczFormal.T42A
