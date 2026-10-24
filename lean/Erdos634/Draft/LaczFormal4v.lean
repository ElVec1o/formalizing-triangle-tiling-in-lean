-- Draft/LaczFormal4v.lean -- Laczkovich, DCG 19 (1998), LEMMA 9 (the counting bound), ARITHMETIC statement, formal:
--   For n >= 1 and a_1..a_n in (0,2), a_i != 1, sum a_i < n, the set `S9 n a` of triples (x,y,z) (positive, sum 1) admitting a system `MSys` (conditions (i') [weaker than the printed (i)], (ii), (iii), (iv))
--   has at most  C9 * n^6  elements, C9 = 144 * 121^4 + 2101^4 (explicit absolute constant).
--   Route (printed): minimal N; Case I N <= 120 n: Cramer on a pair with D != 0 (Lemma 10), parameters (2n+2)^2 values of the right sides and 4 free coefficients per row;
--   Case II N > 120 n: Lemma 13 (denominator <= 2100).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Lemma 9), Beeson, Beeson-Zhang.
import Erdos634.Draft.LaczFormal4u

open scoped BigOperators Classical

namespace Erdos634.Draft.LaczFormal4

set_option maxHeartbeats 6400000

/-- The set of triples counted in Lemma 9. -/
def S9 (n : ℕ) (a : Fin n → ℝ) : Set (Fin 3 → ℝ) :=
  {v | (∀ l, 0 < v l) ∧ v 0 + v 1 + v 2 = 1 ∧ Nonempty (MSys n a v)}

/-- Cramer's rule as a map from the data of two rows. -/
noncomputable def Phi (x : ((Fin 3 → ℕ) × ℝ) × ((Fin 3 → ℕ) × ℝ)) : Fin 3 → ℝ :=
  ![((((x.1.1 1 : ℤ) * x.2.1 2 - x.1.1 2 * x.2.1 1 : ℤ) : ℝ) * 1 + (((x.2.1 1 : ℤ) - x.2.1 2 : ℤ) : ℝ) * x.1.2 + (((x.1.1 2 : ℤ) - x.1.1 1 : ℤ) : ℝ) * x.2.2) /
      ((Erdos634.Draft.LaczFormal.detD (x.1.1 0) (x.1.1 1) (x.1.1 2) (x.2.1 0) (x.2.1 1) (x.2.1 2) : ℤ) : ℝ),
    (((-((x.1.1 0 : ℤ) * x.2.1 2 - x.1.1 2 * x.2.1 0) : ℤ) : ℝ) * 1 + (((x.2.1 2 : ℤ) - x.2.1 0 : ℤ) : ℝ) * x.1.2 + (((x.1.1 0 : ℤ) - x.1.1 2 : ℤ) : ℝ) * x.2.2) /
      ((Erdos634.Draft.LaczFormal.detD (x.1.1 0) (x.1.1 1) (x.1.1 2) (x.2.1 0) (x.2.1 1) (x.2.1 2) : ℤ) : ℝ),
    ((((x.1.1 0 : ℤ) * x.2.1 1 - x.1.1 1 * x.2.1 0 : ℤ) : ℝ) * 1 + (((x.2.1 0 : ℤ) - x.2.1 1 : ℤ) : ℝ) * x.1.2 + (((x.1.1 1 : ℤ) - x.1.1 0 : ℤ) : ℝ) * x.2.2) /
      ((Erdos634.Draft.LaczFormal.detD (x.1.1 0) (x.1.1 1) (x.1.1 2) (x.2.1 0) (x.2.1 1) (x.2.1 2) : ℤ) : ℝ)]

theorem phi_eq {v : Fin 3 → ℝ} (hs : v 0 + v 1 + v 2 = 1) (w w' : Fin 3 → ℕ) (c c' : ℝ)
    (hw : ∑ l, (w l : ℝ) * v l = c) (hw' : ∑ l, (w' l : ℝ) * v l = c')
    (hD : Erdos634.Draft.LaczFormal.detD (w 0) (w 1) (w 2) (w' 0) (w' 1) (w' 2) ≠ 0) :
    Phi ((w, c), (w', c')) = v := by
  rw [Fin.sum_univ_three] at hw hw'
  have hDr : ((Erdos634.Draft.LaczFormal.detD (w 0) (w 1) (w 2) (w' 0) (w' 1) (w' 2) : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hD
  have h0 := Erdos634.Draft.LaczFormal.cramer_alpha (α := v 0) (β := v 1) (γ := v 2) (π' := 1) (δi := c) (δj := c')
    (pi := w 0) (qi := w 1) (ri := w 2) (pj := w' 0) (qj := w' 1) (rj := w' 2) hs (by push_cast; linarith) (by push_cast; linarith)
  have h1 := Erdos634.Draft.LaczFormal.cramer_beta (α := v 0) (β := v 1) (γ := v 2) (π' := 1) (δi := c) (δj := c')
    (pi := w 0) (qi := w 1) (ri := w 2) (pj := w' 0) (qj := w' 1) (rj := w' 2) hs (by push_cast; linarith) (by push_cast; linarith)
  have h2 := Erdos634.Draft.LaczFormal.cramer_gamma (α := v 0) (β := v 1) (γ := v 2) (π' := 1) (δi := c) (δj := c')
    (pi := w 0) (qi := w 1) (ri := w 2) (pj := w' 0) (qj := w' 1) (rj := w' 2) hs (by push_cast; linarith) (by push_cast; linarith)
  funext l
  rcases (by decide : ∀ l : Fin 3, l = 0 ∨ l = 1 ∨ l = 2) l with rfl | rfl | rfl
  · show _ / _ = v 0
    rw [div_eq_iff hDr]
    push_cast at h0 ⊢
    linarith
  · show _ / _ = v 1
    rw [div_eq_iff hDr]
    push_cast at h1 ⊢
    linarith
  · show _ / _ = v 2
    rw [div_eq_iff hDr]
    push_cast at h2 ⊢
    linarith

/-- Coefficient vectors with all entries `<= B` and a zero entry. -/
noncomputable def VecF (B : ℕ) : Finset (Fin 3 → ℕ) :=
  ((Finset.range (B + 1) ×ˢ Finset.range (B + 1)).image (fun p => (![0, p.1, p.2] : Fin 3 → ℕ))) ∪
  ((Finset.range (B + 1) ×ˢ Finset.range (B + 1)).image (fun p => (![p.1, 0, p.2] : Fin 3 → ℕ))) ∪
  ((Finset.range (B + 1) ×ˢ Finset.range (B + 1)).image (fun p => (![p.1, p.2, 0] : Fin 3 → ℕ)))

theorem VecF_card (B : ℕ) : (VecF B).card ≤ 3 * (B + 1) ^ 2 := by
  unfold VecF
  calc _ ≤ ((Finset.range (B + 1) ×ˢ Finset.range (B + 1)).image (fun p => (![0, p.1, p.2] : Fin 3 → ℕ))).card +
        ((Finset.range (B + 1) ×ˢ Finset.range (B + 1)).image (fun p => (![p.1, 0, p.2] : Fin 3 → ℕ))).card +
        ((Finset.range (B + 1) ×ˢ Finset.range (B + 1)).image (fun p => (![p.1, p.2, 0] : Fin 3 → ℕ))).card := by
        refine le_trans (Finset.card_union_le _ _) ?_
        have := Finset.card_union_le ((Finset.range (B + 1) ×ˢ Finset.range (B + 1)).image (fun p => (![0, p.1, p.2] : Fin 3 → ℕ)))
          ((Finset.range (B + 1) ×ˢ Finset.range (B + 1)).image (fun p => (![p.1, 0, p.2] : Fin 3 → ℕ)))
        omega
    _ ≤ (B + 1) * (B + 1) + (B + 1) * (B + 1) + (B + 1) * (B + 1) := by
        have h : ∀ f : ℕ × ℕ → (Fin 3 → ℕ), ((Finset.range (B + 1) ×ˢ Finset.range (B + 1)).image f).card ≤ (B + 1) * (B + 1) := by
          intro f
          refine le_trans Finset.card_image_le ?_
          simp
        have := h (fun p => (![0, p.1, p.2] : Fin 3 → ℕ))
        have := h (fun p => (![p.1, 0, p.2] : Fin 3 → ℕ))
        have := h (fun p => (![p.1, p.2, 0] : Fin 3 → ℕ))
        omega
    _ = 3 * (B + 1) ^ 2 := by ring

theorem mem_VecF {B : ℕ} {w : Fin 3 → ℕ} (hb : ∀ l, w l ≤ B) (hz : w 0 = 0 ∨ w 1 = 0 ∨ w 2 = 0) : w ∈ VecF B := by
  unfold VecF
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range]
  rcases hz with h | h | h
  · left; left
    refine ⟨(w 1, w 2), ⟨by have := hb 1; omega, by have := hb 2; omega⟩, ?_⟩
    funext l; fin_cases l <;> simp [h]
  · left; right
    refine ⟨(w 0, w 2), ⟨by have := hb 0; omega, by have := hb 2; omega⟩, ?_⟩
    funext l; fin_cases l <;> simp [h]
  · right
    refine ⟨(w 0, w 1), ⟨by have := hb 0; omega, by have := hb 1; omega⟩, ?_⟩
    funext l; fin_cases l <;> simp [h]

end Erdos634.Draft.LaczFormal4

#print axioms Erdos634.Draft.LaczFormal4.phi_eq
#print axioms Erdos634.Draft.LaczFormal4.VecF_card
#print axioms Erdos634.Draft.LaczFormal4.mem_VecF
