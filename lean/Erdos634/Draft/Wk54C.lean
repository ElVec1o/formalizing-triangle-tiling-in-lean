import Mathlib
import Erdos634.Draft.Wk54A
import Erdos634.Draft.Wk54B

/-!
# Wk54C: Laczkovich, Combinatorica 10 (1990), Theorem 21, steps (c)-(f): the counting core (2026-11-26)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorem 21, pp. 294-296).

Abstract form of the print's argument.  `V` = the set of vertices of the tiles, `S1 subset V` = those that are vertices of `P`; for `v` in `V`, `(a v, b v, c v)` = numbers of tile corners at `v` with
angle `alpha, beta, gamma` (so the left-hand side of (10)/(11)/(12) is `a v alpha + b v beta + c v gamma`).
Hypotheses (all discharged in Wk54D from the tiling): the totals `sum a = sum b = sum c` (the print: "as they involve all the angles of the triangles `Delta_1..Delta_N`", each count is `N`);
`v` in `V \ S1`: the sum is `pi` or `2 pi` ((12), (11)); `v` in `S1`: the sum is a polygon angle `delta v` with `0 < delta v < pi` (10);
`r_P <= r_Delta <= 2` (Theorem 20 (iii)); `r_Delta = 2` gives `Q`-independence of `alpha, beta, gamma`; `r_P = 0` and `r_Delta = 1` give rational `delta` and `NoRat alpha beta`.
Conclusion: (i) some `delta_v` in the list, or (ii) `r_P = r_Delta <= 1`.
Witness and controls: the hypotheses are discharged for real tilings in Wk54E (`thm21`) and Wk54F (`thm21_octagon`, `noRat_fails_rational`, `hLI_fails_rational`); there is no separate toy instance here.
-/

namespace Erdos634.Draft.Wk54C

open Real Erdos634.Draft.Wk54A Erdos634.Draft.Wk54B

theorem NoRat.symm' {α β : ℝ} (h : NoRat α β) : NoRat β α := by
  intro a b A B s t hd h1 h2
  exact h b a B A s t (by intro hh; apply hd; linarith) (by linarith) (by linarith)

theorem thm21_core {ι : Type*} [DecidableEq ι] (V S1 : Finset ι) (hS : S1 ⊆ V) (hne : S1.Nonempty)
    (a b c : ι → ℕ) (hab : ∑ v ∈ V, a v = ∑ v ∈ V, b v) (hbc : ∑ v ∈ V, b v = ∑ v ∈ V, c v)
    (α β γ : ℝ) (hα : 0 < α) (hαβ : α ≤ β) (hβγ : β ≤ γ) (hs : α + β + γ = π)
    (δ : ι → ℝ)
    (hS0 : ∀ v ∈ V \ S1, ∃ w : ℕ, (w = 1 ∨ w = 2) ∧ (a v : ℝ) * α + b v * β + c v * γ = w * π)
    (hS1 : ∀ v ∈ S1, (a v : ℝ) * α + b v * β + c v * γ = δ v ∧ 0 < δ v ∧ δ v < π)
    (rP rD : ℕ) (hPD : rP ≤ rD) (hD2 : rD ≤ 2)
    (hLI : rD = 2 → ∀ (x y z w : ℤ), (x : ℝ) * α + y * β + z * γ = w * π → x = w ∧ y = w ∧ z = w)
    (hrat : rP = 0 → rD = 1 → (∀ v ∈ S1, ∃ s : ℚ, δ v = s * π) ∧ NoRat α β) :
    (∃ v ∈ S1, InList21 α β γ (δ v)) ∨ (rP = rD ∧ rD ≤ 1) := by
  by_contra hcon
  rcases not_or.mp hcon with ⟨h1, h2⟩
  have hpi := Real.pi_pos
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have hγ : 0 < γ := lt_of_lt_of_le hβ hβγ
  -- the form of the polygon-vertex equations
  have hform : ∀ v ∈ S1, (c v = 1 ∧ b v = 0 ∧ 2 ≤ a v) ∨ (c v = 0 ∧ 2 ≤ max (a v) (b v)) := by
    intro v hv
    obtain ⟨he, h0, hπ⟩ := hS1 v hv
    have := classify α β γ hα hαβ hβγ hs (a v) (b v) (c v) (by rw [he]; exact h0) (by rw [he]; exact hπ)
    rcases this with h | h | h
    · exact absurd ⟨v, hv, by rw [← he]; exact h⟩ h1
    · exact Or.inl h
    · exact Or.inr h
  have hge : ∀ v ∈ S1, c v ≤ a v := by
    intro v hv
    rcases hform v hv with h | h <;> omega
  have hsd : ∀ f : ι → ℕ, ∑ v ∈ V \ S1, f v + ∑ v ∈ S1, f v = ∑ v ∈ V, f v := fun f => Finset.sum_sdiff hS
  have hD : rD = 2 ∨ (rP = 0 ∧ rD = 1) := by omega
  rcases hD with hD | ⟨hP0, hD1⟩
  · -- r_Delta = 2
    have hLI' := hLI hD
    have heq : ∀ v ∈ V \ S1, a v = b v ∧ b v = c v := by
      intro v hv
      obtain ⟨w, -, hw⟩ := hS0 v hv
      have := hLI' (a v) (b v) (c v) w (by push_cast; exact hw)
      omega
    have hA : ∑ v ∈ V \ S1, a v = ∑ v ∈ V \ S1, c v :=
      Finset.sum_congr rfl (fun v hv => by have := heq v hv; omega)
    have hB : ∑ v ∈ V \ S1, b v = ∑ v ∈ V \ S1, c v :=
      Finset.sum_congr rfl (fun v hv => (heq v hv).2)
    have hAc : ∑ v ∈ S1, a v = ∑ v ∈ S1, c v := by
      have := hsd a; have := hsd c; omega
    have hBc : ∑ v ∈ S1, b v = ∑ v ∈ S1, c v := by
      have := hsd b; have := hsd c; omega
    have hall : ∀ v ∈ S1, a v = c v := fun v hv =>
      ((Finset.sum_eq_sum_iff_of_le hge).mp hAc.symm v hv).symm
    have hF14 : ∀ v ∈ S1, c v = 0 ∧ a v = 0 ∧ 2 ≤ b v := by
      intro v hv
      have := hall v hv
      rcases hform v hv with h | h <;> omega
    have hc0 : ∑ v ∈ S1, c v = 0 := Finset.sum_eq_zero (fun v hv => (hF14 v hv).1)
    obtain ⟨v0, hv0⟩ := hne
    have : 2 ≤ ∑ v ∈ S1, b v := le_trans (hF14 v0 hv0).2.2 (Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) hv0)
    omega
  · -- r_P = 0, r_Delta = 1
    obtain ⟨hrat1, hno⟩ := hrat hP0 hD1
    by_cases h13 : ∃ v ∈ S1, c v = 1 ∧ b v = 0 ∧ 2 ≤ a v
    · obtain ⟨v0, hv0, hc1, hb0, ha2⟩ := h13
      have hlt : ∑ v ∈ S1, c v < ∑ v ∈ S1, a v :=
        Finset.sum_lt_sum hge ⟨v0, hv0, by omega⟩
      have hlt2 : ∑ v ∈ V \ S1, a v < ∑ v ∈ V \ S1, c v := by
        have := hsd a; have := hsd c; omega
      obtain ⟨v1, hv1, hlt1⟩ := Finset.exists_lt_of_sum_lt hlt2
      obtain ⟨w, hw, hwe⟩ := hS0 v1 hv1
      obtain ⟨he, h0, hπ⟩ := hS1 v0 hv0
      obtain ⟨s, hsδ⟩ := hrat1 v0 hv0
      refine case1_core α β γ (δ v0) hs hα h0 hπ hno ⟨s, hsδ⟩ (a v0) (a v1) (b v1) (c v1) w hw ?_ ha2 hwe hlt1
      rw [← he, hb0, hc1]; push_cast; ring
    · have hF14 : ∀ v ∈ S1, c v = 0 ∧ 2 ≤ max (a v) (b v) := by
        intro v hv
        rcases hform v hv with h | h
        · exact absurd ⟨v, hv, h⟩ h13
        · exact h
      have hc0 : ∑ v ∈ S1, c v = 0 := Finset.sum_eq_zero (fun v hv => (hF14 v hv).1)
      obtain ⟨v0, hv0⟩ := hne
      obtain ⟨hc00, hmax⟩ := hF14 v0 hv0
      obtain ⟨he, h0, hπ⟩ := hS1 v0 hv0
      obtain ⟨s, hsδ⟩ := hrat1 v0 hv0
      rcases le_total (b v0) (a v0) with hba | hab0
      · -- k = a v0 >= max(m,2)
        have ha2 : 2 ≤ a v0 := by omega
        have hpos : 0 < ∑ v ∈ S1, a v :=
          lt_of_lt_of_le (by omega) (Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) hv0)
        have hlt2 : ∑ v ∈ V \ S1, a v < ∑ v ∈ V \ S1, c v := by
          have := hsd a; have := hsd c; omega
        obtain ⟨v1, hv1, hlt1⟩ := Finset.exists_lt_of_sum_lt hlt2
        obtain ⟨w, hw, hwe⟩ := hS0 v1 hv1
        have hconc := case2_core α β γ (δ v0) hs hα h0 hπ hno ⟨s, hsδ⟩ (a v0) (b v0) (a v1) (b v1) (c v1) w hw
          (by rw [← he, hc00]; push_cast; ring) ha2 hba hwe hlt1
        apply h1
        refine ⟨v0, hv0, ?_⟩
        unfold InList21
        rcases hconc with h | h
        · right; right; right; left; exact h
        · right; right; left; exact h
      · -- m = b v0 >= max(k,2): exchange alpha, beta
        have hb2 : 2 ≤ b v0 := by omega
        have hpos : 0 < ∑ v ∈ S1, b v :=
          lt_of_lt_of_le (by omega) (Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) hv0)
        have hlt2 : ∑ v ∈ V \ S1, b v < ∑ v ∈ V \ S1, c v := by
          have := hsd b; have := hsd c; omega
        obtain ⟨v1, hv1, hlt1⟩ := Finset.exists_lt_of_sum_lt hlt2
        obtain ⟨w, hw, hwe⟩ := hS0 v1 hv1
        have hconc := case2_core β α γ (δ v0) (by linarith) hβ h0 hπ (NoRat.symm' hno) ⟨s, hsδ⟩ (b v0) (a v0) (b v1) (a v1) (c v1) w hw
          (by rw [← he, hc00]; push_cast; ring) hb2 hab0 (by linear_combination hwe) hlt1
        apply h1
        refine ⟨v0, hv0, ?_⟩
        unfold InList21
        rcases hconc with h | h
        · right; right; right; right; left; exact h
        · right; right; left; exact h

end Erdos634.Draft.Wk54C

#print axioms Erdos634.Draft.Wk54C.thm21_core
