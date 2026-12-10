import Erdos634.Draft.Wk60A

/-!
# Wk60B: DCG 19 Theorem 3, the arithmetic of the proof (equation (5) and the Case I / Case II split)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.
Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3.
Data (as in the print): `n` corners with labels `(p_i, r_i)` (interior angle `p_i delta + r_i gamma`, `delta = pi - gamma`), `m` further tile vertices
with labels `(pp_i, rr_i)` and `pp_i delta + rr_i gamma = v_i pi`, `v_i in {1,2}`; equation (4) `sum p + sum pp = sum r + sum rr`; the polygon angle sum `(n-2) pi`.
`choose_k` (this file): if `P = sum p > R = sum r` then there are `k >= 4`, `W in {1,2}` with `k gamma = W pi` (Case I `W = 1`, Case II `W = 2`),
`P - R = s k`, `s >= 1`, `gamma < pi/2`.  (`arith_core` with the corner count `P + R < 2n` is in Wk60C.)
-/

namespace Erdos634.Draft.Wk60

open Real

/-- if `k0 gamma = W pi` and `k gamma = (c W) pi` then `k = c k0`. -/
theorem mult_of {γ : ℝ} {k0 W c : ℕ} {k : ℤ} (h0 : 0 < γ) (hk0 : (k0 : ℝ) * γ = W * π)
    (hk : (k : ℝ) * γ = ((c * W : ℕ) : ℝ) * π) : k = (c : ℤ) * k0 := by
  have : (k : ℝ) = (c : ℝ) * k0 := by
    apply mul_right_cancel₀ h0.ne'
    push_cast at hk
    calc (k : ℝ) * γ = c * (W * π) := by rw [hk]; ring
      _ = (c * k0) * γ := by rw [← hk0]; ring
  exact_mod_cast this

theorem choose_k {n m : ℕ} {γ : ℝ} (p r : Fin n → ℕ) (pp rr vv : Fin m → ℕ)
    (h0 : 0 < γ) (h1 : γ < π) (h2 : γ ≠ π / 2) (h3 : γ ≠ π / 3) (h4 : γ ≠ 2 * π / 3)
    (hv : ∀ i, vv i = 1 ∨ vv i = 2)
    (heq : ∀ i, (pp i : ℝ) * (π - γ) + rr i * γ = vv i * π)
    (hbal : ∑ i, p i + ∑ i, pp i = ∑ i, r i + ∑ i, rr i)
    (hPR : ∑ i, r i < ∑ i, p i) :
    ∃ k s W : ℕ, 4 ≤ k ∧ 1 ≤ s ∧ (W = 1 ∨ W = 2) ∧ (k : ℝ) * γ = W * π ∧ γ < π / 2 ∧
      ((∑ i, p i : ℕ) : ℤ) - ((∑ i, r i : ℕ) : ℤ) = (s : ℤ) * k := by
  have hpi := Real.pi_pos
  have hbalZ : (∑ i, (p i : ℤ)) + ∑ i, (pp i : ℤ) = (∑ i, (r i : ℤ)) + ∑ i, (rr i : ℤ) := by
    exact_mod_cast hbal
  have hPRZ : (∑ i, (r i : ℤ)) < ∑ i, (p i : ℤ) := by exact_mod_cast hPR
  have hK : ∑ i, ((rr i : ℤ) - pp i) = (∑ i, (p i : ℤ)) - ∑ i, (r i : ℤ) := by
    rw [Finset.sum_sub_distrib]; linarith
  have hkw : ∀ i, (((rr i : ℤ) - pp i : ℤ) : ℝ) * γ = (((vv i : ℤ) - pp i : ℤ) : ℝ) * π := by
    intro i; push_cast; linear_combination heq i
  -- some k_j > 0
  obtain ⟨j, hj⟩ : ∃ j, 0 < (rr j : ℤ) - pp j := by
    by_contra hcon
    push_neg at hcon
    have : ∑ i, ((rr i : ℤ) - pp i) ≤ 0 := Finset.sum_nonpos (fun i _ => hcon i)
    linarith
  -- w_j > 0
  have hwj : 0 < (vv j : ℤ) - pp j := by
    by_contra hc
    push_neg at hc
    have h5 : (((vv j : ℤ) - pp j : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hc
    have h6 : (0 : ℝ) < (((rr j : ℤ) - pp j : ℤ) : ℝ) := by exact_mod_cast hj
    have h7 := hkw j
    nlinarith [mul_pos h6 h0, mul_nonneg (neg_nonneg.2 h5) hpi.le]
  obtain ⟨kj, hkj⟩ : ∃ k : ℕ, (rr j : ℤ) - pp j = k := ⟨((rr j : ℤ) - pp j).toNat, by omega⟩
  obtain ⟨Wj, hWj⟩ : ∃ W : ℕ, (vv j : ℤ) - pp j = W := ⟨((vv j : ℤ) - pp j).toNat, by omega⟩
  have hW12j : Wj = 1 ∨ Wj = 2 := by rcases hv j with h | h <;> omega
  have hkWj : (kj : ℝ) * γ = Wj * π := by
    have := hkw j
    rw [hkj, hWj] at this
    exact_mod_cast this
  obtain ⟨hk4j, hγ⟩ := k_ge_four h0 h1 h2 h3 h4 (by omega) hW12j hkWj
  -- k_i >= 0 for all i
  have hnn : ∀ i, 0 ≤ (rr i : ℤ) - pp i := by
    intro i
    by_contra hneg
    push_neg at hneg
    obtain ⟨mm, hmm⟩ : ∃ q : ℕ, (pp i : ℤ) - rr i = q := ⟨((pp i : ℤ) - rr i).toNat, by omega⟩
    have hmmR : (mm : ℝ) = (pp i : ℝ) - rr i := by
      have : ((mm : ℤ) : ℝ) = (((pp i : ℤ) - rr i : ℤ) : ℝ) := by rw [hmm]
      push_cast at this; linarith
    have hm1 : 1 ≤ mm := by omega
    have hm1R : (1 : ℝ) ≤ mm := by exact_mod_cast hm1
    have hmh : (mm : ℝ) * (π - γ) = ((vv i : ℝ) - rr i) * π := by
      rw [hmmR]; linear_combination heq i
    have hpos : (0 : ℝ) < (vv i : ℝ) - rr i := by
      by_contra hc
      push_neg at hc
      nlinarith [mul_nonneg (neg_nonneg.2 hc) hpi.le, mul_pos (by linarith : (0 : ℝ) < mm) (by linarith : (0 : ℝ) < π - γ)]
    have hposZ : 0 < (vv i : ℤ) - rr i := by exact_mod_cast hpos
    obtain ⟨z, hz⟩ : ∃ z : ℕ, (vv i : ℤ) - rr i = z := ⟨((vv i : ℤ) - rr i).toNat, by omega⟩
    have hz12 : z = 1 ∨ z = 2 := by rcases hv i with h | h <;> omega
    have hzR : (z : ℝ) = (vv i : ℝ) - rr i := by
      have : ((z : ℤ) : ℝ) = (((vv i : ℤ) - rr i : ℤ) : ℝ) := by rw [hz]
      push_cast at this; linarith
    exact no_neg_angle h0 hγ h3 hm1 hz12 (by rw [hzR]; exact hmh)
  -- w_i >= 0 for all i
  have hw0 : ∀ i, 0 ≤ (vv i : ℤ) - pp i := by
    intro i
    by_contra hc
    push_neg at hc
    have h5 : (((vv i : ℤ) - pp i : ℤ) : ℝ) < 0 := by exact_mod_cast hc
    have h6 : (0 : ℝ) ≤ (((rr i : ℤ) - pp i : ℤ) : ℝ) := by exact_mod_cast hnn i
    have h7 := hkw i
    nlinarith [mul_nonneg h6 h0.le, mul_pos (neg_pos.2 h5) hpi]
  have hwi : ∀ i, (vv i : ℤ) - pp i = 0 ∨ (vv i : ℤ) - pp i = 1 ∨ (vv i : ℤ) - pp i = 2 := by
    intro i; have := hw0 i; rcases hv i with h | h <;> omega
  -- the common step
  have hfin : ∀ (k0 W : ℕ), 4 ≤ k0 → (W = 1 ∨ W = 2) → (k0 : ℝ) * γ = W * π →
      (∀ i, ∃ c : ℕ, (vv i : ℤ) - pp i = ((c * W : ℕ) : ℤ)) →
      ∃ k s W : ℕ, 4 ≤ k ∧ 1 ≤ s ∧ (W = 1 ∨ W = 2) ∧ (k : ℝ) * γ = W * π ∧ γ < π / 2 ∧
      ((∑ i, p i : ℕ) : ℤ) - ((∑ i, r i : ℕ) : ℤ) = (s : ℤ) * k := by
    intro k0 W hk0 hW hkW hc
    choose c hc using hc
    have hmul : ∀ i, (rr i : ℤ) - pp i = (c i : ℤ) * k0 := by
      intro i
      apply mult_of h0 hkW
      have := hkw i
      rw [hc i] at this
      exact_mod_cast this
    have hsum : ((∑ i, p i : ℕ) : ℤ) - ((∑ i, r i : ℕ) : ℤ) = ((∑ i, c i : ℕ) : ℤ) * k0 := by
      push_cast
      rw [← hK, Finset.sum_congr rfl (fun i _ => hmul i), ← Finset.sum_mul]
    refine ⟨k0, ∑ i, c i, W, hk0, ?_, hW, hkW, hγ, hsum⟩
    by_contra hs
    have hs0 : ∑ i, c i = 0 := by omega
    rw [hs0] at hsum
    push_cast at hsum
    have : ((∑ i, r i : ℕ) : ℤ) < ((∑ i, p i : ℕ) : ℤ) := by exact_mod_cast hPR
    omega
  by_cases hI : ∃ i, (vv i : ℤ) - pp i = 1
  · -- Case I
    obtain ⟨i0, hi0⟩ := hI
    have hk0pos : 0 < (rr i0 : ℤ) - pp i0 := by
      by_contra hc
      push_neg at hc
      have h5 : (((rr i0 : ℤ) - pp i0 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hc
      have := hkw i0
      rw [hi0] at this
      push_cast at this h5
      nlinarith [mul_nonneg (neg_nonneg.2 h5) h0.le, hpi]
    obtain ⟨k0, hk0⟩ : ∃ k : ℕ, (rr i0 : ℤ) - pp i0 = k := ⟨((rr i0 : ℤ) - pp i0).toNat, by omega⟩
    have hkW : (k0 : ℝ) * γ = ((1 : ℕ) : ℝ) * π := by
      have := hkw i0
      rw [hk0, hi0] at this
      exact_mod_cast this
    obtain ⟨hk4, _⟩ := k_ge_four h0 h1 h2 h3 h4 (by omega) (Or.inl rfl) hkW
    refine hfin k0 1 hk4 (Or.inl rfl) hkW ?_
    intro i
    rcases hwi i with h | h | h
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩
    · exact ⟨2, by simpa using h⟩
  · -- Case II: all w_i in {0, 2}; the original j has w_j = 2
    push_neg at hI
    have hW2 : Wj = 2 := by
      rcases hW12j with h | h
      · exact absurd (by rw [hWj, h]; rfl) (hI j)
      · exact h
    subst hW2
    refine hfin kj 2 hk4j (Or.inr rfl) hkWj ?_
    intro i
    rcases hwi i with h | h | h
    · exact ⟨0, by simpa using h⟩
    · exact absurd h (hI i)
    · exact ⟨1, by simpa using h⟩

end Erdos634.Draft.Wk60
