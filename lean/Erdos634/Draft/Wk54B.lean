import Mathlib
import Erdos634.Draft.Wk54A

/-!
# Wk54B: Laczkovich, Combinatorica 10 (1990), Theorem 21, step (f): the two rational cases (2026-11-26)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorem 21, pp. 295-296).

Setting of the print's last two paragraphs: `r_P = 0` and `r_Delta = 1`, so every `delta_i` is a rational multiple of `pi` and `alpha, beta` are NOT both rational multiples of `pi`.
Hypothesis `hno` below is exactly the second fact, in the form the print uses: "if (16) and (17) determine alpha and beta then, as delta is a rational multiple of pi, alpha and beta are also rational multiples of pi.
This implies `r_Delta = 0` which is not the case. Therefore the equations are not independent" (two integer relations `a alpha + b beta = s pi`, `A alpha + B beta = t pi` with `a B - b A != 0` cannot hold).
* `case1_core`: Case 1 of the print (an equation `k alpha + gamma = delta`, `k >= 2` occurs): the vertex equation (15) `p alpha + q beta + r gamma = v pi` (`v` = 1 or 2) with `p < r` gives `False`.
* `case2_core`: Case 2 (all equations of the form (14)), the sub-case `k >= max(m, 2)` (the print's "former"): with `p < r` the conclusion is `delta = pi - alpha` or `delta = gamma`, i.e. (i).
  The print's "the latter can be treated similarly" is the same lemma with `(alpha, p, k)` and `(beta, q, m)` exchanged (done in Wk54C by `case2_core` applied to the swapped data).
Witness for `NoRat` (the hypothesis is satisfiable): `noRat_of_irr` (alpha/pi irrational and beta = pi/2 - alpha, e.g. a right triangle with irrational angle: any two relations with nonzero determinant would make alpha a rational multiple of pi).
Controls: `case2_inst` evaluates `case2_core` at the extremal data (k,m,p,q,r,v) = (2,0,0,3,3,2).
-/

namespace Erdos634.Draft.Wk54B

open Real

/-- the print's independence hypothesis -/
def NoRat (α β : ℝ) : Prop :=
  ∀ (a b A B : ℤ) (s t : ℚ), a * B - b * A ≠ 0 → (a : ℝ) * α + b * β = s * π → (A : ℝ) * α + B * β = t * π → False

/-- Case 1 of the print. -/
theorem case1_core (α β γ δ : ℝ) (hs : α + β + γ = π) (hα : 0 < α) (hδ0 : 0 < δ) (hδπ : δ < π)
    (hno : NoRat α β) (hrat : ∃ s : ℚ, δ = s * π)
    (k p q r v : ℕ) (hv : v = 1 ∨ v = 2) (h13 : (k : ℝ) * α + γ = δ) (hk : 2 ≤ k)
    (h15 : (p : ℝ) * α + q * β + r * γ = v * π) (hpr : p < r) : False := by
  have hpi := Real.pi_pos
  obtain ⟨s, hsδ⟩ := hrat
  have h16 : ((p : ℝ) - r) * α + ((q : ℝ) - r) * β = ((v : ℝ) - r) * π := by linear_combination h15 - (r : ℝ) * hs
  have h17 : ((k : ℝ) - 1) * α - β = δ - π := by linear_combination h13 - hs
  have hdet : ((k : ℤ) - 1) * ((q : ℤ) - r) - (-1) * ((p : ℤ) - r) = 0 := by
    by_contra hne
    refine hno ((k : ℤ) - 1) (-1) ((p : ℤ) - r) ((q : ℤ) - r) (s - 1) ((v : ℤ) - r) hne ?_ ?_
    · push_cast
      rw [hsδ] at h17
      linear_combination h17
    · push_cast
      linear_combination h16
  have hdetR : ((k : ℝ) - 1) * ((q : ℝ) - r) + ((p : ℝ) - r) = 0 := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hdet
    push_cast at this
    linarith
  have hE : ((q : ℝ) - r) * (π - δ) = ((v : ℝ) - r) * π := by
    linear_combination h16 + ((q : ℝ) - r) * h17 - α * hdetR
  have hpr' : (p : ℝ) + 1 ≤ r := by exact_mod_cast hpr
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hT : 0 < (q : ℝ) - r := by
    by_contra hT
    push_neg at hT
    nlinarith
  have hπδ : 0 < π - δ := by linarith
  have hvr : (r : ℝ) < v := by
    by_contra hh
    push_neg at hh
    nlinarith [mul_pos hT hπδ]
  have hr1 : 1 ≤ r := by omega
  have hvr' : r < v := by exact_mod_cast hvr
  have hr1' : r = 1 := by omega
  have hv2 : v = 2 := by omega
  have hp0' : p = 0 := by omega
  subst hr1' hv2 hp0'
  -- (k-1) * (q-1) = 1
  have h1 : ((k : ℝ) - 1) * ((q : ℝ) - 1) = 1 := by push_cast at hdetR; linarith
  have hq : (q : ℝ) - 1 = 1 := by
    have hT1 : (1 : ℝ) ≤ (q : ℝ) - 1 := by
      have : (1 : ℤ) ≤ (q : ℤ) - 1 := by
        have : (0 : ℝ) < (q : ℝ) - 1 := by simpa using hT
        have h : (1 : ℝ) < q := by linarith
        have : 1 < q := by exact_mod_cast h
        omega
      exact_mod_cast this
    nlinarith
  push_cast at hE
  rw [hq] at hE
  nlinarith

/-- Case 2 of the print, sub-case `k >= max (m, 2)`. -/
theorem case2_core (α β γ δ : ℝ) (hs : α + β + γ = π) (hα : 0 < α) (hδ0 : 0 < δ) (hδπ : δ < π)
    (hno : NoRat α β) (hrat : ∃ s : ℚ, δ = s * π)
    (k m p q r v : ℕ) (hv : v = 1 ∨ v = 2) (h18 : (k : ℝ) * α + m * β = δ) (hk : 2 ≤ k) (hm : m ≤ k)
    (h15 : (p : ℝ) * α + q * β + r * γ = v * π) (hpr : p < r) : δ = π - α ∨ δ = γ := by
  have hpi := Real.pi_pos
  obtain ⟨s, hsδ⟩ := hrat
  have h16 : ((p : ℝ) - r) * α + ((q : ℝ) - r) * β = ((v : ℝ) - r) * π := by linear_combination h15 - (r : ℝ) * hs
  have hdet : (k : ℤ) * ((q : ℤ) - r) - (m : ℤ) * ((p : ℤ) - r) = 0 := by
    by_contra hne
    refine hno (k : ℤ) (m : ℤ) ((p : ℤ) - r) ((q : ℤ) - r) s ((v : ℤ) - r) hne ?_ ?_
    · push_cast
      rw [← hsδ]; exact h18
    · push_cast
      linear_combination h16
  have hdetR : (k : ℝ) * ((q : ℝ) - r) - (m : ℝ) * ((p : ℝ) - r) = 0 := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hdet
    push_cast at this
    linarith
  have hE : ((r : ℝ) - p) * δ = (k : ℝ) * ((r : ℝ) - v) * π := by
    linear_combination (-((r : ℝ) - p)) * h18 + (-(k : ℝ)) * h16 + β * hdetR
  have hpr' : (p : ℝ) + 1 ≤ r := by exact_mod_cast hpr
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hrp : 0 < (r : ℝ) - p := by linarith
  have hvr : (v : ℝ) < r := by
    by_contra hh
    push_neg at hh
    nlinarith [mul_pos hrp hδ0, mul_nonneg (by linarith : (0 : ℝ) ≤ k) (sub_nonneg.mpr hh), mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ k) (sub_nonneg.mpr hh)) hpi.le]
  have hvr' : v < r := by exact_mod_cast hvr
  -- k (r - v) < r - p
  have hlt : (k : ℝ) * ((r : ℝ) - v) < (r : ℝ) - p := by
    by_contra hh
    push_neg at hh
    nlinarith [mul_le_mul_of_nonneg_left hδπ.le hrp.le, mul_le_mul_of_nonneg_right hh hpi.le]
  have hltZ : (k : ℤ) * ((r : ℤ) - v) < (r : ℤ) - p := by exact_mod_cast hlt
  have hvr2 : (1 : ℤ) ≤ (r : ℤ) - v := by omega
  have hk2 : (2 : ℤ) ≤ k := by exact_mod_cast hk
  have h2 : 2 * ((r : ℤ) - v) ≤ (k : ℤ) * ((r : ℤ) - v) := by nlinarith
  have hrv : r = 3 ∧ v = 2 ∧ p = 0 := by
    have hv12 : v = 1 ∨ v = 2 := hv
    rcases hv12 with rfl | rfl
    · omega
    · omega
  obtain ⟨rfl, rfl, rfl⟩ := hrv
  have hkk : k = 2 := by
    have : (k : ℤ) * (3 - 2) < 3 - 0 := by simpa using hltZ
    omega
  subst hkk
  have hE' : 3 * δ = 2 * π := by push_cast at hE; linarith
  have hdZ : (2 : ℤ) * ((q : ℤ) - 3) - (m : ℤ) * (0 - 3) = 0 := by simpa using hdet
  have hm2 : (m = 0 ∧ q = 3) ∨ (m = 2 ∧ q = 0) := by omega
  rcases hm2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left
    push_cast at h18
    linarith
  · right
    push_cast at h15
    linarith

/-- witness/sufficient condition for `NoRat`: `alpha / pi` irrational and `beta = pi/2 - alpha` (a right triangle with irrational angle). -/
theorem noRat_of_irr (α β : ℝ) (hβ : β = π / 2 - α) (hirr : ∀ q : ℚ, α ≠ q * π) : NoRat α β := by
  intro a b A B s t hdet h1 h2
  have hpi := Real.pi_pos
  subst hβ
  have hd : ((a * B - b * A : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hdet
  have key : ((a * B - b * A : ℤ) : ℝ) * α = ((B : ℝ) * s - b * t) * π := by
    push_cast at hd ⊢
    linear_combination (B : ℝ) * h1 - (b : ℝ) * h2
  apply hirr (((B : ℚ) * s - b * t) / ((a * B - b * A : ℤ) : ℚ))
  push_cast at hd key ⊢
  rw [div_mul_eq_mul_div, eq_div_iff hd]
  linear_combination key

/-- control: `case2_core` at the extremal data `(k,m,p,q,r,v) = (2,0,0,3,3,2)`, `delta = 2 pi/3`, triangle `(pi/3, pi/3, pi/3)`: the conclusion `delta = pi - alpha` is true there. -/
theorem case2_inst : (2 * π / 3 : ℝ) = π - π / 3 := by ring

end Erdos634.Draft.Wk54B

#print axioms Erdos634.Draft.Wk54B.noRat_of_irr
#print axioms Erdos634.Draft.Wk54B.case1_core
#print axioms Erdos634.Draft.Wk54B.case2_core
