import Erdos634.Draft.Wk38Trap

/-!
# Wk48A: gluing `TrapDec` pieces with disjoint interiors (DCG 19 Lemma 7, atom S0)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425.
`Wk38Trap.TrapDec.union` glues across a separating line.  Lemma 7 (base case: grid of parallelograms; surgery: `loopRegion A =
loopRegion A' ∪ T_1 ∪ ... ∪ T_m`) needs the general form: if `S₁, S₂` have disjoint interiors, the decompositions glue.
-/

namespace Erdos634.Draft.Wk48

open Erdos634.Geometry Erdos634.Draft.Wk38

/-- General gluing: decompositions of `S₁`, `S₂` with disjoint interiors give a decomposition of `S₁ ∪ S₂`. -/
theorem TrapDec.union' {γ δ : ℝ} {S₁ S₂ : Set Plane} {n₁ n₂ : ℕ}
    (h₁ : TrapDec γ δ S₁ n₁) (h₂ : TrapDec γ δ S₂ n₂) (hd : Disjoint (interior S₁) (interior S₂)) :
    TrapDec γ δ (S₁ ∪ S₂) (n₁ + n₂) := by
  classical
  obtain ⟨F₁, c₁, t₁, u₁, d₁⟩ := h₁
  obtain ⟨F₂, c₂, t₂, u₂, d₂⟩ := h₂
  have sub₁ : ∀ T ∈ F₁, T ⊆ S₁ := fun T hT => u₁ ▸ Set.subset_sUnion_of_mem (by exact_mod_cast hT)
  have sub₂ : ∀ T ∈ F₂, T ⊆ S₂ := fun T hT => u₂ ▸ Set.subset_sUnion_of_mem (by exact_mod_cast hT)
  refine ⟨F₁ ∪ F₂, (Finset.card_union_le _ _).trans (Nat.add_le_add c₁ c₂), ?_, ?_, ?_⟩
  · intro T hT
    rcases Finset.mem_union.mp hT with h | h
    · exact t₁ T h
    · exact t₂ T h
  · push_cast
    rw [Set.sUnion_union, u₁, u₂]
  · intro T hT T' hT' hne
    have cross : ∀ A ∈ F₁, ∀ B ∈ F₂, Disjoint (interior A) (interior B) := fun A hA B hB =>
      hd.mono (interior_mono (sub₁ A hA)) (interior_mono (sub₂ B hB))
    rcases Finset.mem_union.mp hT with h | h <;> rcases Finset.mem_union.mp hT' with h' | h'
    · exact d₁ T h T' h' hne
    · exact cross T h T' h'
    · exact (cross T' h' T h).symm
    · exact d₂ T h T' h' hne

theorem TrapDec.empty (γ δ : ℝ) : TrapDec γ δ (∅ : Set Plane) 0 :=
  ⟨∅, by simp, by simp, by simp, by simp⟩

theorem TrapDec.mono {γ δ : ℝ} {S : Set Plane} {n n' : ℕ} (h : TrapDec γ δ S n) (hn : n ≤ n') : TrapDec γ δ S n' := by
  obtain ⟨F, c, t, u, d⟩ := h
  exact ⟨F, c.trans hn, t, u, d⟩

end Erdos634.Draft.Wk48
