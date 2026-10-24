import Erdos634.Draft.LaczFormalDM140Thm42B1

/-! Laczkovich DM 140 Thm 4.2, generated chunk (code/gen42/gen.py injB injC). NOTE, UNAUDITED.  Credit: Laczkovich, Beeson-Zhang. Register V22. -/

set_option maxHeartbeats 4000000
open Erdos634.Draft.LaczFormal4 (T3 Out)
namespace Erdos634.Draft.LaczFormal.T42A

theorem inj_13 {a0 a1 a2 α β γ α' β' γ' : ℝ} (hs : a0 + a1 + a2 = Real.pi) (hNC : ¬ (Rat' a0 ∧ Rat' a1 ∧ Rat' a2)) 
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi) (hα' : 0 < α') (hβ' : 0 < β') (hγ' : 0 < γ') (hsum' : α' + β' + γ' = Real.pi)
    (h : C13 a0 a1 a2 α β γ) (h' : C13 a0 a1 a2 α' β' γ') :
    α = α' ∧ β = β' ∧ γ = γ' := by
  obtain ⟨e1, t⟩ := h
  obtain ⟨e1', t'⟩ := h'
  unfold Erdos634.Draft.LaczFormal4.T3 at t t'
  rcases t with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> rcases t' with ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ <;>
    first
      | (exact ⟨by linarith, by linarith, by linarith⟩)
      | (exact (by linarith : False).elim)
      | (exact absurd (rat_all hs (1/3:ℚ) (1/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)

theorem inj_14 {a0 a1 a2 α β γ α' β' γ' : ℝ} (hs : a0 + a1 + a2 = Real.pi) (hNC : ¬ (Rat' a0 ∧ Rat' a1 ∧ Rat' a2)) 
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi) (hα' : 0 < α') (hβ' : 0 < β') (hγ' : 0 < γ') (hsum' : α' + β' + γ' = Real.pi)
    (h : C14 a0 a1 a2 α β γ) (h' : C14 a0 a1 a2 α' β' γ') :
    (α = α' ∧ β = β' ∧ γ = γ') ∨ (α = β' ∧ β = α' ∧ γ = γ') := by
  obtain ⟨e1, t⟩ := h
  obtain ⟨e1', t'⟩ := h'
  unfold Erdos634.Draft.LaczFormal4.T3 at t t'
  rcases t with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> rcases t' with ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ <;>
    first
      | (exact Or.inl ⟨by linarith, by linarith, by linarith⟩)
      | (exact Or.inr ⟨by linarith, by linarith, by linarith⟩)
      | (exact (by linarith : False).elim)
      | (exact absurd (rat_all hs (1/3:ℚ) (1/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)

theorem inj_7_C {a0 a1 a2 α β γ α' β' γ' : ℝ} (hs : a0 + a1 + a2 = Real.pi) (hNC : ¬ (Rat' a0 ∧ Rat' a1 ∧ Rat' a2)) (n01 : a0 ≠ a1) (n02 : a0 ≠ a2) (n12 : a1 ≠ a2) (p0 : a0 ≠ Real.pi / 3) (p1 : a1 ≠ Real.pi / 3) (p2 : a2 ≠ Real.pi / 3)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi) (hα' : 0 < α') (hβ' : 0 < β') (hγ' : 0 < γ') (hsum' : α' + β' + γ' = Real.pi)
    (h : C7 a0 a1 a2 α β γ) (h' : C7 a0 a1 a2 α' β' γ') :
    α = α' ∧ β = β' ∧ γ = γ' := by
  obtain ⟨e1, e2, t⟩ := h
  obtain ⟨e1', e2', t'⟩ := h'
  unfold Erdos634.Draft.LaczFormal4.T3 at t t'
  rcases t with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> rcases t' with ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ <;>
    first
      | (exact ⟨by linarith, by linarith, by linarith⟩)
      | (exact (by linarith : False).elim)
      | (exact (n01 (by linarith)).elim)
      | (exact (n02 (by linarith)).elim)
      | (exact (n12 (by linarith)).elim)
      | (exact (p0 (by linarith)).elim)
      | (exact (p1 (by linarith)).elim)
      | (exact (p2 (by linarith)).elim)
      | (exact absurd (rat_all hs (0:ℚ) (0:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (0:ℚ) (1:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/7:ℚ) (2/7:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/7:ℚ) (4/7:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/5:ℚ) (2/5:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/4:ℚ) (1/4:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/4:ℚ) (1/2:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (2/7:ℚ) (1/7:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (2/7:ℚ) (4/7:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (2/5:ℚ) (1/5:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (2/5:ℚ) (2/5:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/2:ℚ) (1/4:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (4/7:ℚ) (1/7:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (4/7:ℚ) (2/7:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1:ℚ) (0:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)

theorem inj_9_C {a0 a1 a2 α β γ α' β' γ' : ℝ} (hs : a0 + a1 + a2 = Real.pi) (hNC : ¬ (Rat' a0 ∧ Rat' a1 ∧ Rat' a2)) (n01 : a0 ≠ a1) (n02 : a0 ≠ a2) (n12 : a1 ≠ a2) (p0 : a0 ≠ Real.pi / 3) (p1 : a1 ≠ Real.pi / 3) (p2 : a2 ≠ Real.pi / 3)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi) (hα' : 0 < α') (hβ' : 0 < β') (hγ' : 0 < γ') (hsum' : α' + β' + γ' = Real.pi)
    (h : C9 a0 a1 a2 α β γ) (h' : C9 a0 a1 a2 α' β' γ') :
    α = α' ∧ β = β' ∧ γ = γ' := by
  obtain ⟨e1, e2, t⟩ := h
  obtain ⟨e1', e2', t'⟩ := h'
  unfold Erdos634.Draft.LaczFormal4.T3 at t t'
  rcases t with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> rcases t' with ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ <;>
    first
      | (exact ⟨by linarith, by linarith, by linarith⟩)
      | (exact (by linarith : False).elim)
      | (exact (n01 (by linarith)).elim)
      | (exact (n02 (by linarith)).elim)
      | (exact (n12 (by linarith)).elim)
      | (exact (p0 (by linarith)).elim)
      | (exact (p1 (by linarith)).elim)
      | (exact (p2 (by linarith)).elim)
      | (exact absurd (rat_all hs (0:ℚ) (1/2:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (2/13:ℚ) (5/13:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (2/13:ℚ) (6/13:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/5:ℚ) (2/5:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (2/7:ℚ) (2/7:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (2/7:ℚ) (3/7:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (5/13:ℚ) (2/13:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (5/13:ℚ) (6/13:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (2/5:ℚ) (1/5:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (2/5:ℚ) (2/5:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (3/7:ℚ) (2/7:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (6/13:ℚ) (2/13:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (6/13:ℚ) (5/13:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/2:ℚ) (0:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/2:ℚ) (1/2:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)

theorem inj_11_C {a0 a1 a2 α β γ α' β' γ' : ℝ} (hs : a0 + a1 + a2 = Real.pi) (hNC : ¬ (Rat' a0 ∧ Rat' a1 ∧ Rat' a2)) (n01 : a0 ≠ a1) (n02 : a0 ≠ a2) (n12 : a1 ≠ a2) (p0 : a0 ≠ Real.pi / 3) (p1 : a1 ≠ Real.pi / 3) (p2 : a2 ≠ Real.pi / 3)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi) (hα' : 0 < α') (hβ' : 0 < β') (hγ' : 0 < γ') (hsum' : α' + β' + γ' = Real.pi)
    (h : C11 a0 a1 a2 α β γ) (h' : C11 a0 a1 a2 α' β' γ') :
    α = α' ∧ β = β' ∧ γ = γ' := by
  obtain ⟨e1, t⟩ := h
  obtain ⟨e1', t'⟩ := h'
  unfold Erdos634.Draft.LaczFormal4.T3 at t t'
  rcases t with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> rcases t' with ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ <;>
    first
      | (exact ⟨by linarith, by linarith, by linarith⟩)
      | (exact (by linarith : False).elim)
      | (exact (n01 (by linarith)).elim)
      | (exact (n02 (by linarith)).elim)
      | (exact (n12 (by linarith)).elim)
      | (exact (p0 (by linarith)).elim)
      | (exact (p1 (by linarith)).elim)
      | (exact (p2 (by linarith)).elim)
      | (exact absurd (rat_all hs (0:ℚ) (0:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (0:ℚ) (1:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/7:ℚ) (2/7:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/7:ℚ) (4/7:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/5:ℚ) (2/5:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/4:ℚ) (1/4:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/4:ℚ) (1/2:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (2/7:ℚ) (1/7:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (2/7:ℚ) (4/7:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (2/5:ℚ) (1/5:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (2/5:ℚ) (2/5:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/2:ℚ) (1/4:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (4/7:ℚ) (1/7:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (4/7:ℚ) (2/7:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1:ℚ) (0:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)

theorem inj_12_C {a0 a1 a2 α β γ α' β' γ' : ℝ} (hs : a0 + a1 + a2 = Real.pi) (hNC : ¬ (Rat' a0 ∧ Rat' a1 ∧ Rat' a2)) (n01 : a0 ≠ a1) (n02 : a0 ≠ a2) (n12 : a1 ≠ a2) (p0 : a0 ≠ Real.pi / 3) (p1 : a1 ≠ Real.pi / 3) (p2 : a2 ≠ Real.pi / 3)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi) (hα' : 0 < α') (hβ' : 0 < β') (hγ' : 0 < γ') (hsum' : α' + β' + γ' = Real.pi)
    (h : C12 a0 a1 a2 α β γ) (h' : C12 a0 a1 a2 α' β' γ') :
    α = α' ∧ β = β' ∧ γ = γ' := by
  obtain ⟨e1, t⟩ := h
  obtain ⟨e1', t'⟩ := h'
  unfold Erdos634.Draft.LaczFormal4.T3 at t t'
  rcases t with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> rcases t' with ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ <;>
    first
      | (exact ⟨by linarith, by linarith, by linarith⟩)
      | (exact (by linarith : False).elim)
      | (exact (n01 (by linarith)).elim)
      | (exact (n02 (by linarith)).elim)
      | (exact (n12 (by linarith)).elim)
      | (exact (p0 (by linarith)).elim)
      | (exact (p1 (by linarith)).elim)
      | (exact (p2 (by linarith)).elim)
      | (exact absurd (rat_all hs (0:ℚ) (1/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (0:ℚ) (2/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/9:ℚ) (4/9:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (2/9:ℚ) (2/9:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (2/9:ℚ) (5/9:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/3:ℚ) (0:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (1/3:ℚ) (2/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (4/9:ℚ) (1/9:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (4/9:ℚ) (4/9:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (5/9:ℚ) (2/9:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (2/3:ℚ) (0:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)
      | (exact absurd (rat_all hs (2/3:ℚ) (1/3:ℚ) (by push_cast; linarith) (by push_cast; linarith)) hNC)

end Erdos634.Draft.LaczFormal.T42A
