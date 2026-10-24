-- Draft/LaczFormalDM140T51p0.lean -- Laczkovich (Discrete Math. 140 (1995)) THEOREM 5.1, output EXACTLY AS PRINTED (journal p. 89-90).
--   `Out51p` : clauses (i)-(vii) one for one, clause (iii) = exactly the four printed triples with T equilateral.
--   `thm51_similar_printed` : hypotheses of `thm51_similar`, conclusion `Out51p`.  The two extra Lean disjuncts of `Out51x`
--   (pi/3,pi/6,pi/2) and (pi/3,pi/3,pi/3) with T equilateral are printed clauses (ii) and (i) respectively.
-- NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 5.1), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDM140T51n

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.RG Erdos634.TilePlacement
open Erdos634.Draft.LaczFormal4 (T3)
open Erdos634.Draft.LaczFormal4.T51d (Tri6 Out51x)
open Erdos634.Draft.LaczFormal.T51i4 (Case7)

namespace Erdos634.Draft.LaczFormal.T51p

/-- The four triples printed in clause (iii). -/
def Tri4 (α β γ : ℝ) : Prop :=
  (α = Real.pi / 6 ∧ β = Real.pi / 6 ∧ γ = 2 * Real.pi / 3) ∨
  (α = Real.pi / 3 ∧ β = Real.pi / 12 ∧ γ = 7 * Real.pi / 12) ∨
  (α = Real.pi / 3 ∧ β = Real.pi / 30 ∧ γ = 19 * Real.pi / 30) ∨
  (α = Real.pi / 3 ∧ β = 7 * Real.pi / 30 ∧ γ = 13 * Real.pi / 30)

/-- **Theorem 5.1 (DM 140), exactly as printed.** -/
def Out51p (α β γ a0 a1 a2 : ℝ) : Prop :=
  T3 a0 a1 a2 α β γ ∨                                                   -- (i)
  (γ = Real.pi / 2 ∧ T3 a0 a1 a2 α α (2 * β)) ∨                         -- (ii)
  (T3 a0 a1 a2 (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) ∧ Tri4 α β γ) ∨ -- (iii)
  (α = Real.pi / 6 ∧ β = Real.pi / 6 ∧ γ = 2 * Real.pi / 3 ∧ T3 a0 a1 a2 (Real.pi / 6) (Real.pi / 3) (Real.pi / 2)) ∨ -- (iv)
  (α = Real.pi / 10 ∧ β = 3 * Real.pi / 10 ∧ γ = 6 * Real.pi / 10 ∧ T3 a0 a1 a2 (3 * Real.pi / 10) (3 * Real.pi / 10) (4 * Real.pi / 10)) ∨ -- (v)
  (α = Real.pi / 10 ∧ β = 2 * Real.pi / 10 ∧ γ = 7 * Real.pi / 10 ∧ T3 a0 a1 a2 (Real.pi / 10) (Real.pi / 10) (8 * Real.pi / 10)) ∨ -- (vi)
  (Case7 α β γ ∧ T3 a0 a1 a2 (Real.pi / 4) (Real.pi / 4) (Real.pi / 2))  -- (vii)

theorem out51p_of_x {α β γ a0 a1 a2 : ℝ} (h : Out51x α β γ a0 a1 a2) : Out51p α β γ a0 a1 a2 := by
  unfold Out51x at h
  rcases h with h | h | ⟨hT, ht⟩ | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · rcases ht with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hT, Or.inl ⟨h1, h2, h3⟩⟩))
    · -- (pi/3,pi/6,pi/2): printed clause (ii)
      refine Or.inr (Or.inl ⟨h3, ?_⟩)
      have : 2 * β = Real.pi / 3 := by rw [h2]; ring
      rw [this, h1]; exact hT
    · exact Or.inr (Or.inr (Or.inl ⟨hT, Or.inr (Or.inl ⟨h1, h2, h3⟩)⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨hT, Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨hT, Or.inr (Or.inr (Or.inr ⟨h1, h2, h3⟩))⟩))
    · -- (pi/3)^3: printed clause (i)
      rw [h1, h2, h3]; exact Or.inl hT
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))

open Erdos634.Draft.LaczFormal.T51i4 in
theorem thm51_similar_printed {N : ℕ} (D : SimRD N) (T : Tri) (hreg : D.region = T.carrier)
    (hrat : ∀ l, ∃ q : ℚ, D.model.angleAt l = q * Real.pi) :
    ∃ σ ρ : Equiv.Perm (Fin 3), Out51p (D.model.angleAt (σ 0)) (D.model.angleAt (σ 1)) (D.model.angleAt (σ 2))
      (T.angleAt (ρ 0)) (T.angleAt (ρ 1)) (T.angleAt (ρ 2)) := by
  obtain ⟨σ, ρ, h⟩ := Erdos634.Draft.LaczFormal.T51n.thm51_similar_exact D T hreg hrat
  exact ⟨σ, ρ, out51p_of_x h⟩

theorem witness_printed :
    ∃ σ ρ : Equiv.Perm (Fin 3), Out51p
      ((Erdos634.Draft.LaczFormal.T51h6.oneTile Erdos634.Draft.LaczFormal.T51h6.T1).model.angleAt (σ 0))
      ((Erdos634.Draft.LaczFormal.T51h6.oneTile Erdos634.Draft.LaczFormal.T51h6.T1).model.angleAt (σ 1))
      ((Erdos634.Draft.LaczFormal.T51h6.oneTile Erdos634.Draft.LaczFormal.T51h6.T1).model.angleAt (σ 2))
      (Erdos634.Draft.LaczFormal.T51h6.T1.angleAt (ρ 0)) (Erdos634.Draft.LaczFormal.T51h6.T1.angleAt (ρ 1))
      (Erdos634.Draft.LaczFormal.T51h6.T1.angleAt (ρ 2)) := by
  obtain ⟨σ, ρ, h⟩ := Erdos634.Draft.LaczFormal.T51n.witness_exact
  exact ⟨σ, ρ, out51p_of_x h⟩

end Erdos634.Draft.LaczFormal.T51p

#print axioms Erdos634.Draft.LaczFormal.T51p.thm51_similar_printed
#print axioms Erdos634.Draft.LaczFormal.T51p.witness_printed
