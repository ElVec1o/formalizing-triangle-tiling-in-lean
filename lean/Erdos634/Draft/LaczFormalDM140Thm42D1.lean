import Erdos634.Draft.LaczFormalDM140Thm42C3

/-!
# Laczkovich DM 140 Thm 4.2, chunk D1: the counting core.
For target angles `a0 a1 a2` (sum `pi`, not all rational multiples of `pi`), the set `Good` of shapes `{alpha, beta, gamma}` of positive triples with sum `pi`
satisfying Thm 4.1's `Out` has `encard <= 6` (`good_encard_le_six`), hence is finite with `ncard <= 6`.  Three cases: T isosceles; T scalene with an angle `pi/3`
(<= 3); T scalene without `pi/3` (<= 5).  Each family of `Out` is shown to have at most one shape (generated lemmas of chunks B), or to be empty (chunks C).
NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 4.2), Beeson-Zhang, Beeson-Rosu.  Register V22.
-/

open Erdos634.Draft.LaczFormal4 (T3 Out)

namespace Erdos634.Draft.LaczFormal.T42A

theorem ms_a (x y z : ℝ) : ({x,y,z} : Multiset ℝ) = {z,y,x} := by
  simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero]
  rw [Multiset.cons_swap x y, Multiset.cons_swap x z, Multiset.cons_swap y z]
theorem ms_b (x y z : ℝ) : ({x,y,z} : Multiset ℝ) = {y,z,x} := by
  simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero]; rw [Multiset.cons_swap x y, Multiset.cons_swap x z]
theorem ms_c (x y z : ℝ) : ({x,y,z} : Multiset ℝ) = {z,x,y} := by
  simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero]; rw [Multiset.cons_swap y z, Multiset.cons_swap x z]
theorem ms_d (x y z : ℝ) : ({x,y,z} : Multiset ℝ) = {x,z,y} := by
  simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero]; rw [Multiset.cons_swap y z]
theorem ms_e (x y z : ℝ) : ({x,y,z} : Multiset ℝ) = {y,x,z} := by
  simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero]; rw [Multiset.cons_swap x y]

theorem t3_ms {a0 a1 a2 x y z : ℝ} (h : T3 a0 a1 a2 x y z) : ({x,y,z} : Multiset ℝ) = {a0,a1,a2} := by
  unfold T3 at h
  rcases h with ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ <;> rw [h0,h1,h2]
  · exact ms_d x y z
  · exact ms_e x y z
  · exact ms_b x y z
  · exact ms_c x y z
  · exact ms_a x y z

/-- shapes realised by branch `C` -/
def Fam (C : ℝ → ℝ → ℝ → Prop) : Set (Multiset ℝ) :=
  {m | ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = Real.pi ∧ m = {α, β, γ} ∧ C α β γ}

def Good (a0 a1 a2 : ℝ) : Set (Multiset ℝ) :=
  {m | ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = Real.pi ∧ m = {α, β, γ} ∧ Out α β γ a0 a1 a2}

theorem enc_empty {C : ℝ → ℝ → ℝ → Prop}
    (h : ∀ α β γ : ℝ, 0 < α → 0 < β → 0 < γ → α + β + γ = Real.pi → C α β γ → False) :
    (Fam C).encard ≤ ((0 : ℕ) : ℕ∞) := by
  have : Fam C = ∅ := by
    ext m; constructor
    · rintro ⟨α, β, γ, h1, h2, h3, h4, -, hC⟩; exact (h α β γ h1 h2 h3 h4 hC).elim
    · intro h; exact h.elim
  simp [this]

theorem enc_one {C : ℝ → ℝ → ℝ → Prop}
    (h : ∀ α β γ α' β' γ' : ℝ, 0 < α → 0 < β → 0 < γ → α + β + γ = Real.pi → 0 < α' → 0 < β' → 0 < γ' →
      α' + β' + γ' = Real.pi → C α β γ → C α' β' γ' → α = α' ∧ β = β' ∧ γ = γ') :
    (Fam C).encard ≤ ((1 : ℕ) : ℕ∞) := by
  rw [Nat.cast_one, Set.encard_le_one_iff]
  rintro m m' ⟨α, β, γ, h1, h2, h3, h4, rfl, hC⟩ ⟨α', β', γ', h1', h2', h3', h4', rfl, hC'⟩
  obtain ⟨e1, e2, e3⟩ := h α β γ α' β' γ' h1 h2 h3 h4 h1' h2' h3' h4' hC hC'
  rw [e1, e2, e3]

theorem enc_one_swap {C : ℝ → ℝ → ℝ → Prop}
    (h : ∀ α β γ α' β' γ' : ℝ, 0 < α → 0 < β → 0 < γ → α + β + γ = Real.pi → 0 < α' → 0 < β' → 0 < γ' →
      α' + β' + γ' = Real.pi → C α β γ → C α' β' γ' →
      (α = α' ∧ β = β' ∧ γ = γ') ∨ (α = β' ∧ β = α' ∧ γ = γ')) :
    (Fam C).encard ≤ ((1 : ℕ) : ℕ∞) := by
  rw [Nat.cast_one, Set.encard_le_one_iff]
  rintro m m' ⟨α, β, γ, h1, h2, h3, h4, rfl, hC⟩ ⟨α', β', γ', h1', h2', h3', h4', rfl, hC'⟩
  rcases h α β γ α' β' γ' h1 h2 h3 h4 h1' h2' h3' h4' hC hC' with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
  · rw [e1, e2, e3]
  · rw [e1, e2, e3]; exact ms_e _ _ _ |>.symm

theorem enc_C1 (a0 a1 a2 : ℝ) : (Fam (C1 a0 a1 a2)).encard ≤ ((1 : ℕ) : ℕ∞) := by
  rw [Nat.cast_one, Set.encard_le_one_iff]
  rintro m m' ⟨α, β, γ, -, -, -, -, rfl, hC⟩ ⟨α', β', γ', -, -, -, -, rfl, hC'⟩
  rw [t3_ms hC, t3_ms hC']

theorem enc_union {α : Type*} {s t : Set α} {m n : ℕ} (hs : s.encard ≤ (m : ℕ∞)) (ht : t.encard ≤ (n : ℕ∞)) :
    (s ∪ t).encard ≤ ((m + n : ℕ) : ℕ∞) := by
  refine (Set.encard_union_le s t).trans ?_
  push_cast; exact add_le_add hs ht

end Erdos634.Draft.LaczFormal.T42A
