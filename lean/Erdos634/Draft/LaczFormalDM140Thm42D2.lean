import Erdos634.Draft.LaczFormalDM140Thm42D1

/-! Laczkovich DM 140 Thm 4.2, chunk D2: cover of `Good` by the families and the three cases.  NOTE, UNAUDITED.  Credit: Laczkovich, Beeson-Zhang. Register V22. -/

open Erdos634.Draft.LaczFormal4 (T3 Out)

namespace Erdos634.Draft.LaczFormal.T42A

def C58 (a0 a1 a2 α β γ : ℝ) : Prop := C5 a0 a1 a2 α β γ ∨ C8 a0 a1 a2 α β γ

theorem good_enc {a0 a1 a2 : ℝ} {b1 b2 b3 b4 b58 b6 b7 b9 b10 b11 b12 b13 b14 b15 : ℕ}
    (h1 : (Fam (C1 a0 a1 a2)).encard ≤ ((b1 : ℕ) : ℕ∞)) (h2 : (Fam (C2 a0 a1 a2)).encard ≤ ((b2 : ℕ) : ℕ∞)) (h3 : (Fam (C3 a0 a1 a2)).encard ≤ ((b3 : ℕ) : ℕ∞)) (h4 : (Fam (C4 a0 a1 a2)).encard ≤ ((b4 : ℕ) : ℕ∞)) (h58 : (Fam (C58 a0 a1 a2)).encard ≤ ((b58 : ℕ) : ℕ∞)) (h6 : (Fam (C6 a0 a1 a2)).encard ≤ ((b6 : ℕ) : ℕ∞)) (h7 : (Fam (C7 a0 a1 a2)).encard ≤ ((b7 : ℕ) : ℕ∞)) (h9 : (Fam (C9 a0 a1 a2)).encard ≤ ((b9 : ℕ) : ℕ∞)) (h10 : (Fam (C10 a0 a1 a2)).encard ≤ ((b10 : ℕ) : ℕ∞)) (h11 : (Fam (C11 a0 a1 a2)).encard ≤ ((b11 : ℕ) : ℕ∞)) (h12 : (Fam (C12 a0 a1 a2)).encard ≤ ((b12 : ℕ) : ℕ∞)) (h13 : (Fam (C13 a0 a1 a2)).encard ≤ ((b13 : ℕ) : ℕ∞)) (h14 : (Fam (C14 a0 a1 a2)).encard ≤ ((b14 : ℕ) : ℕ∞)) (h15 : (Fam (C15 a0 a1 a2)).encard ≤ ((b15 : ℕ) : ℕ∞)) :
    (Good a0 a1 a2).encard ≤ ((b1+b2+b3+b4+b58+b6+b7+b9+b10+b11+b12+b13+b14+b15 : ℕ) : ℕ∞) := by
  have sub : Good a0 a1 a2 ⊆ Fam (C1 a0 a1 a2) ∪ Fam (C2 a0 a1 a2) ∪ Fam (C3 a0 a1 a2) ∪ Fam (C4 a0 a1 a2) ∪ Fam (C58 a0 a1 a2) ∪ Fam (C6 a0 a1 a2) ∪ Fam (C7 a0 a1 a2) ∪ Fam (C9 a0 a1 a2) ∪ Fam (C10 a0 a1 a2) ∪ Fam (C11 a0 a1 a2) ∪ Fam (C12 a0 a1 a2) ∪ Fam (C13 a0 a1 a2) ∪ Fam (C14 a0 a1 a2) ∪ Fam (C15 a0 a1 a2) := by
    rintro m ⟨α, β, γ, hα, hβ, hγ, hs, rfl, hO⟩
    have K : ∀ C : ℝ → ℝ → ℝ → Prop, C α β γ → ({α, β, γ} : Multiset ℝ) ∈ Fam C := fun C h => ⟨α, β, γ, hα, hβ, hγ, hs, rfl, h⟩
    simp only [Set.mem_union]
    rcases out_cases hO with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · have := K (C1 a0 a1 a2) h; tauto
    · have := K (C2 a0 a1 a2) h; tauto
    · have := K (C3 a0 a1 a2) h; tauto
    · have := K (C4 a0 a1 a2) h; tauto
    · have := K (C58 a0 a1 a2) (Or.inl h); tauto
    · have := K (C6 a0 a1 a2) h; tauto
    · have := K (C7 a0 a1 a2) h; tauto
    · have := K (C58 a0 a1 a2) (Or.inr h); tauto
    · have := K (C9 a0 a1 a2) h; tauto
    · have := K (C10 a0 a1 a2) h; tauto
    · have := K (C11 a0 a1 a2) h; tauto
    · have := K (C12 a0 a1 a2) h; tauto
    · have := K (C13 a0 a1 a2) h; tauto
    · have := K (C14 a0 a1 a2) h; tauto
    · have := K (C15 a0 a1 a2) h; tauto
  exact (Set.encard_le_encard sub).trans (enc_union (enc_union (enc_union (enc_union (enc_union (enc_union (enc_union (enc_union (enc_union (enc_union (enc_union (enc_union (enc_union h1 h2) h3) h4) h58) h6) h7) h9) h10) h11) h12) h13) h14) h15)

end Erdos634.Draft.LaczFormal.T42A
