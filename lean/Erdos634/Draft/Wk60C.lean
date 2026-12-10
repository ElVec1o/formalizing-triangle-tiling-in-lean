import Erdos634.Draft.Wk60B

/-!
# Wk60C: DCG 19 Theorem 3, the arithmetic of the proof, closed (`arith_core`, `arith_either`) -- atom T3-1

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.
Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3 ("We show first that either delta or gamma equals one of the angles of A", Cases I and II).
`arith_core`: hypotheses as printed (`gamma` not in `{pi/2, pi/3, 2pi/3}`, `0 < gamma < pi`, the tile-vertex equations with `v_i in {1,2}`, equation (4), the polygon angle sum
`(n-2) pi = P delta + R gamma`, every corner angle positive i.e. `p_i + r_i >= 1`, `P > R`) give `k >= 4`, `W in {1,2}` with `k gamma = W pi`, `P - R = s k`, `s >= 1`,
`gamma < pi/2`, `P = n - 2 + s W` and a corner `i` with `p_i + r_i = 1` (so its angle is `delta` or `gamma`).  Printed Case I is `W = 1`, Case II is `W = 2`
(the print's `P + R = 2n - 4 - sk + 2s` for Case I is the identity `P + R = 2n - 4 + 2sW - sk` at `W = 1`).
`arith_either`: for `P != R` the same with the roles of `gamma, delta` exchanged when `P < R` (the print's "exchanging the roles").
-/

namespace Erdos634.Draft.Wk60

open Real

theorem arith_core {n m : ℕ} {γ : ℝ} (p r : Fin n → ℕ) (pp rr vv : Fin m → ℕ)
    (h0 : 0 < γ) (h1 : γ < π) (h2 : γ ≠ π / 2) (h3 : γ ≠ π / 3) (h4 : γ ≠ 2 * π / 3)
    (hv : ∀ i, vv i = 1 ∨ vv i = 2)
    (heq : ∀ i, (pp i : ℝ) * (π - γ) + rr i * γ = vv i * π)
    (hbal : ∑ i, p i + ∑ i, pp i = ∑ i, r i + ∑ i, rr i)
    (hang : ((n : ℝ) - 2) * π = (∑ i, (p i : ℝ)) * (π - γ) + (∑ i, (r i : ℝ)) * γ)
    (hpos : ∀ i, 1 ≤ p i + r i)
    (hPR : ∑ i, r i < ∑ i, p i) :
    ∃ k s W : ℕ, 4 ≤ k ∧ 1 ≤ s ∧ (W = 1 ∨ W = 2) ∧ (k : ℝ) * γ = W * π ∧ γ < π / 2 ∧
      ((∑ i, p i : ℕ) : ℤ) - ((∑ i, r i : ℕ) : ℤ) = (s : ℤ) * k ∧
      (∑ i, (p i : ℝ)) = (n : ℝ) - 2 + s * W ∧ ∃ i, p i + r i = 1 := by
  have hpi := Real.pi_pos
  obtain ⟨k, s, W, hk4, hs1, hW, hkW, hγ, hsum⟩ := choose_k p r pp rr vv h0 h1 h2 h3 h4 hv heq hbal hPR
  have hsumR : (∑ i, (p i : ℝ)) - (∑ i, (r i : ℝ)) = (s : ℝ) * k := by
    have : (((∑ i, p i : ℕ) : ℤ) - ((∑ i, r i : ℕ) : ℤ) : ℤ) = (s : ℤ) * k := hsum
    have h' : (((((∑ i, p i : ℕ) : ℤ) - ((∑ i, r i : ℕ) : ℤ) : ℤ)) : ℝ) = (((s : ℤ) * k : ℤ) : ℝ) := by
      rw [this]
    push_cast at h'
    exact h'
  have hP : (∑ i, (p i : ℝ)) = (n : ℝ) - 2 + s * W := by
    have e1 : ((n : ℝ) - 2) * π = ((∑ i, (p i : ℝ)) - s * W) * π := by
      rw [hang]
      have : (s : ℝ) * k * γ = s * W * π := by rw [mul_assoc, hkW]; ring
      nlinarith [hsumR, this]
    have := mul_right_cancel₀ hpi.ne' e1
    linarith
  refine ⟨k, s, W, hk4, hs1, hW, hkW, hγ, hsum, hP, ?_⟩
  have hk4R : (4 : ℝ) ≤ k := by exact_mod_cast hk4
  have hs0 : (0 : ℝ) ≤ s := by positivity
  have hW2 : (W : ℝ) ≤ 2 := by rcases hW with rfl | rfl <;> norm_num
  have hlt : (∑ i, (p i : ℝ)) + (∑ i, (r i : ℝ)) < 2 * n := by
    nlinarith [mul_nonneg hs0 (by linarith : (0 : ℝ) ≤ k - 2 * W)]
  by_contra hno
  push_neg at hno
  have h2le : ∀ i, 2 ≤ p i + r i := fun i => by have := hpos i; have := hno i; omega
  have hge : 2 * n ≤ ∑ i, (p i + r i) := by
    calc 2 * n = ∑ _i : Fin n, 2 := by simp [mul_comm]
      _ ≤ ∑ i, (p i + r i) := Finset.sum_le_sum (fun i _ => h2le i)
  have hgeR : (2 : ℝ) * n ≤ (∑ i, (p i : ℝ)) + (∑ i, (r i : ℝ)) := by
    have : ((2 * n : ℕ) : ℝ) ≤ ((∑ i, (p i + r i) : ℕ) : ℝ) := by exact_mod_cast hge
    push_cast at this
    rw [Finset.sum_add_distrib] at this
    exact this
  linarith

/-- the print's "exchanging the roles of gamma and delta": for `P != R` one of the two cases holds (for `gamma` if `P > R`, for `pi - gamma` if `P < R`). -/
theorem arith_either {n m : ℕ} {γ : ℝ} (p r : Fin n → ℕ) (pp rr vv : Fin m → ℕ)
    (h0 : 0 < γ) (h1 : γ < π) (h2 : γ ≠ π / 2) (h3 : γ ≠ π / 3) (h4 : γ ≠ 2 * π / 3)
    (hv : ∀ i, vv i = 1 ∨ vv i = 2)
    (heq : ∀ i, (pp i : ℝ) * (π - γ) + rr i * γ = vv i * π)
    (hbal : ∑ i, p i + ∑ i, pp i = ∑ i, r i + ∑ i, rr i)
    (hang : ((n : ℝ) - 2) * π = (∑ i, (p i : ℝ)) * (π - γ) + (∑ i, (r i : ℝ)) * γ)
    (hpos : ∀ i, 1 ≤ p i + r i)
    (hne : ∑ i, p i ≠ ∑ i, r i) :
    (∃ k s W : ℕ, 4 ≤ k ∧ 1 ≤ s ∧ (W = 1 ∨ W = 2) ∧ (k : ℝ) * γ = W * π ∧ γ < π / 2 ∧
      ((∑ i, p i : ℕ) : ℤ) - ((∑ i, r i : ℕ) : ℤ) = (s : ℤ) * k ∧ ∃ i, p i + r i = 1) ∨
    (∃ k s W : ℕ, 4 ≤ k ∧ 1 ≤ s ∧ (W = 1 ∨ W = 2) ∧ (k : ℝ) * (π - γ) = W * π ∧ π - γ < π / 2 ∧
      ((∑ i, r i : ℕ) : ℤ) - ((∑ i, p i : ℕ) : ℤ) = (s : ℤ) * k ∧ ∃ i, p i + r i = 1) := by
  have hpi := Real.pi_pos
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · right
    have h0' : 0 < π - γ := by linarith
    have heq' : ∀ i, (rr i : ℝ) * (π - (π - γ)) + pp i * (π - γ) = vv i * π := by
      intro i; have := heq i; linarith
    have hang' : ((n : ℝ) - 2) * π = (∑ i, (r i : ℝ)) * (π - (π - γ)) + (∑ i, (p i : ℝ)) * (π - γ) := by
      rw [hang]; ring
    obtain ⟨k, s, W, a, b, c, d, e, f, _, g⟩ := arith_core (γ := π - γ) r p rr pp vv h0' (by linarith)
      (by intro h; exact h2 (by linarith)) (by intro h; exact h4 (by linarith))
      (by intro h; exact h3 (by linarith)) hv heq' hbal.symm hang' (fun i => by have := hpos i; omega) hlt
    exact ⟨k, s, W, a, b, c, d, e, f, by obtain ⟨i, hi⟩ := g; exact ⟨i, by omega⟩⟩
  · left
    obtain ⟨k, s, W, a, b, c, d, e, f, _, g⟩ := arith_core p r pp rr vv h0 h1 h2 h3 h4 hv heq hbal hang hpos hgt
    exact ⟨k, s, W, a, b, c, d, e, f, g⟩

end Erdos634.Draft.Wk60
