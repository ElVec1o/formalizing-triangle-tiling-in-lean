import Mathlib

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 23 (B5), part C: Lemma 22 for a rectangle, the arithmetic core

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorem 21 and Lemma 22, pp.294-296; the
case `delta = pi/2` of Theorem 21), Beeson-Zhang.  Formalization debt, not progress on the /goal outcomes.

Pure arithmetic, no geometry.  Let `0 < alpha <= beta <= gamma`, `alpha + beta + gamma = pi`, `gamma != pi/2`
(no right angle).  Suppose a finite family of "vertices" `i`, with multiplicities `(p i, q i, r i)` of `alpha, beta, gamma`
satisfying `p i alpha + q i beta + r i gamma = v i pi`, `v i in {1/2, 1, 2}`, totals `sum p = sum q = sum r` (every tile has one angle
of each kind) and at least one vertex with `v = 1/2` (a corner of the rectangle).  Then `alpha/pi` and `beta/pi` are rational
(`rational_of_vertex_eqs`).

The proof is a clean replacement of the case analysis (13)-(18) of the printed proof of Theorem 21:
all relation vectors `(2(p-r), 2(q-r), 2r - 2v)` of `(alpha, beta, pi)` must be parallel to the corner one (otherwise two independent
rational relations force `alpha/pi, beta/pi` rational: `cross_rational`), whence `p = r + t p0`, `q = r + t q0` with
`t = 2v - 2r`; summing, `sum t = 0`, so some vertex has `t < 0`, and non-negativity of `p, q` there forces `p0, q0 <= 1`,
which are excluded (`p0 alpha + q0 beta = pi/2` with no right angle).
`witness_vertex_eqs` shows the hypotheses are satisfiable for `(pi/6, pi/6, 2pi/3)`-type data where the conclusion holds.
-/

namespace Erdos634.Laczkovich.L23C

/-- Two independent integer relations among `(alpha, beta, pi)` make `alpha/pi`, `beta/pi` rational. -/
theorem cross_rational (α β π' : ℝ) (hπ : π' ≠ 0) (x1 x2 x3 y1 y2 y3 : ℤ)
    (hx : (x1 : ℝ) * α + x2 * β + x3 * π' = 0) (hy : (y1 : ℝ) * α + y2 * β + y3 * π' = 0)
    (hcross : ¬ (x2 * y3 - x3 * y2 = 0 ∧ x3 * y1 - x1 * y3 = 0 ∧ x1 * y2 - x2 * y1 = 0)) :
    ∃ a b : ℚ, α = a * π' ∧ β = b * π' := by
  set z1 : ℤ := x2 * y3 - x3 * y2 with hz1
  set z2 : ℤ := x3 * y1 - x1 * y3 with hz2
  set z3 : ℤ := x1 * y2 - x2 * y1 with hz3
  have e1 : (z2 : ℝ) * π' = (z3 : ℝ) * β := by
    rw [hz2, hz3]; push_cast
    linear_combination (y1 : ℝ) * hx - (x1 : ℝ) * hy
  have e2 : (z1 : ℝ) * π' = (z3 : ℝ) * α := by
    rw [hz1, hz3]; push_cast
    linear_combination (-(y2 : ℝ)) * hx + (x2 : ℝ) * hy
  by_cases h3 : z3 = 0
  · exfalso
    apply hcross
    have h3' : (z3 : ℝ) = 0 := by exact_mod_cast h3
    have a2 : (z2 : ℝ) * π' = 0 := by rw [e1, h3']; ring
    have a1 : (z1 : ℝ) * π' = 0 := by rw [e2, h3']; ring
    have b2 : z2 = 0 := by
      have := (mul_eq_zero.mp a2).resolve_right hπ
      exact_mod_cast this
    have b1 : z1 = 0 := by
      have := (mul_eq_zero.mp a1).resolve_right hπ
      exact_mod_cast this
    exact ⟨b1, b2, h3⟩
  · have h3' : (z3 : ℝ) ≠ 0 := by exact_mod_cast h3
    refine ⟨(z1 : ℚ) / z3, (z2 : ℚ) / z3, ?_, ?_⟩
    · push_cast
      field_simp
      linarith
    · push_cast
      field_simp
      linarith

/-- **Lemma 22 for a rectangle, arithmetic core.** -/
theorem rational_of_vertex_eqs {ι : Type*} [Fintype ι] (α β γ : ℝ) (h0 : 0 < α) (hαβ : α ≤ β)
    (hβγ : β ≤ γ) (hsum : α + β + γ = Real.pi) (hγ : γ ≠ Real.pi / 2)
    (p q r : ι → ℕ) (v : ι → ℝ) (hv : ∀ i, v i = 1 / 2 ∨ v i = 1 ∨ v i = 2)
    (heq : ∀ i, (p i : ℝ) * α + q i * β + r i * γ = v i * Real.pi)
    (hp : ∑ i, p i = ∑ i, r i) (hq : ∑ i, q i = ∑ i, r i) (hc : ∃ i, v i = 1 / 2) :
    ∃ a b : ℚ, α = a * Real.pi ∧ β = b * Real.pi := by
  by_contra hirr
  have hpi := Real.pi_pos
  obtain ⟨i0, hi0⟩ := hc
  have hwn : ∀ i, ∃ w : ℕ, (w : ℝ) = 2 * v i ∧ (w = 1 ∨ w = 2 ∨ w = 4) := by
    intro i
    rcases hv i with h | h | h
    · exact ⟨1, by rw [h]; norm_num, Or.inl rfl⟩
    · exact ⟨2, by rw [h]; norm_num, Or.inr (Or.inl rfl)⟩
    · exact ⟨4, by rw [h]; norm_num, Or.inr (Or.inr rfl)⟩
  choose wn hwn1 hwn2 using hwn
  -- Step 0: a half-right-angle vertex contains no gamma
  have hcorner : ∀ i, wn i = 1 → r i = 0 := by
    intro i hw
    have hvi : v i = 1 / 2 := by
      have := hwn1 i
      rw [hw] at this; push_cast at this; linarith
    have he := heq i
    rw [hvi] at he
    have hg3 : Real.pi ≤ 3 * γ := by linarith
    have hpn : (0 : ℝ) ≤ p i := Nat.cast_nonneg _
    have hqn : (0 : ℝ) ≤ q i := Nat.cast_nonneg _
    by_contra hr
    have hr1 : 1 ≤ r i := Nat.one_le_iff_ne_zero.mpr hr
    have hβ0 : 0 < β := by linarith
    have hγ0 : 0 < γ := by linarith
    rcases Nat.lt_or_ge (r i) 2 with h2 | h2
    · have hr1' : r i = 1 := by omega
      rw [hr1'] at he
      push_cast at he
      rcases Nat.eq_zero_or_pos (p i) with hp0 | hp0
      · rcases Nat.eq_zero_or_pos (q i) with hq0 | hq0
        · rw [hp0, hq0] at he; apply hγ; push_cast at he; linarith
        · have : (1 : ℝ) ≤ q i := by exact_mod_cast hq0
          nlinarith
      · have : (1 : ℝ) ≤ p i := by exact_mod_cast hp0
        nlinarith
    · have : (2 : ℝ) ≤ r i := by exact_mod_cast h2
      nlinarith
  -- the relation vector of vertex i, with integer coefficients
  have hrel : ∀ i, ((2 * (p i : ℤ) - 2 * r i : ℤ) : ℝ) * α + ((2 * (q i : ℤ) - 2 * r i : ℤ) : ℝ) * β
      + ((2 * (r i : ℤ) - wn i : ℤ) : ℝ) * Real.pi = 0 := by
    intro i
    push_cast
    linear_combination 2 * heq i - 2 * (r i : ℝ) * hsum - Real.pi * hwn1 i
  have hw0 : wn i0 = 1 := by
    have := hwn1 i0
    rw [hi0] at this
    have : (wn i0 : ℝ) = 1 := by linarith
    exact_mod_cast this
  have hr0 : r i0 = 0 := hcorner i0 hw0
  have he0 := heq i0
  rw [hr0, hi0] at he0
  push_cast at he0
  set p0 := p i0 with hp0def
  set q0 := q i0 with hq0def
  -- parallelism of every relation vector with the corner one
  have hpar : ∀ i, (p i : ℤ) = r i + ((wn i : ℤ) - 2 * r i) * p0 ∧
      (q i : ℤ) = r i + ((wn i : ℤ) - 2 * r i) * q0 := by
    intro i
    have hx := hrel i0
    have hy := hrel i
    by_contra hnp
    apply hirr
    refine cross_rational α β Real.pi hpi.ne' _ _ _ _ _ _ hx hy ?_
    rintro ⟨c1, c2, c3⟩
    apply hnp
    simp only [hr0, hw0] at c1 c2 c3
    push_cast at c1 c2 c3
    constructor <;> linarith
  -- the sums
  have hpq : (p0 : ℤ) ≠ 0 ∨ (q0 : ℤ) ≠ 0 := by
    by_contra hh
    push Not at hh
    have h1 : p0 = 0 := by exact_mod_cast hh.1
    have h2 : q0 = 0 := by exact_mod_cast hh.2
    rw [h1, h2] at he0
    push_cast at he0
    linarith
  have hsumt : ∑ i, ((wn i : ℤ) - 2 * r i) = 0 := by
    have hP : ∑ i, (p i : ℤ) = ∑ i, (r i : ℤ) := by exact_mod_cast hp
    have hQ : ∑ i, (q i : ℤ) = ∑ i, (r i : ℤ) := by exact_mod_cast hq
    have e1 : ∑ i, (p i : ℤ) = ∑ i, (r i : ℤ) + (∑ i, ((wn i : ℤ) - 2 * r i)) * p0 := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => (hpar i).1)
    have e2 : ∑ i, (q i : ℤ) = ∑ i, (r i : ℤ) + (∑ i, ((wn i : ℤ) - 2 * r i)) * q0 := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => (hpar i).2)
    by_contra hne
    rcases hpq with h | h
    · have : (∑ i, ((wn i : ℤ) - 2 * r i)) * p0 = 0 := by linarith
      rcases mul_eq_zero.mp this with h' | h'
      · exact hne h'
      · exact h h'
    · have : (∑ i, ((wn i : ℤ) - 2 * r i)) * q0 = 0 := by linarith
      rcases mul_eq_zero.mp this with h' | h'
      · exact hne h'
      · exact h h'
  have ht0 : (wn i0 : ℤ) - 2 * r i0 = 1 := by rw [hw0, hr0]; norm_num
  obtain ⟨j, hj⟩ : ∃ j, (wn j : ℤ) - 2 * r j < 0 := by
    by_contra hneg
    push Not at hneg
    have := Finset.single_le_sum (f := fun i => ((wn i : ℤ) - 2 * r i)) (fun i _ => hneg i)
      (Finset.mem_univ i0)
    simp only at this
    linarith
  have hwj : wn j = 2 ∨ wn j = 4 := by
    rcases hwn2 j with h | h | h
    · exfalso
      have := hcorner j h
      rw [h, this] at hj
      norm_num at hj
    · exact Or.inl h
    · exact Or.inr h
  obtain ⟨hpj, hqj⟩ := hpar j
  have hpj0 : (0 : ℤ) ≤ p j := Nat.cast_nonneg _
  have hqj0 : (0 : ℤ) ≤ q j := Nat.cast_nonneg _
  have hs : (wn j : ℤ) - 2 * r j ≤ -2 := by
    rcases hwj with h | h <;> rw [h] <;> push_cast <;> omega
  have hwj4 : (wn j : ℤ) ≤ 4 := by rcases hwj with h | h <;> rw [h] <;> norm_num
  have hp1 : p0 ≤ 1 := by
    by_contra h
    have h2 : (2 : ℤ) ≤ p0 := by exact_mod_cast (by omega : 2 ≤ p0)
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ -((wn j : ℤ) - 2 * r j) - 2) (by linarith : (0 : ℤ) ≤ p0 - 2)]
  have hq1 : q0 ≤ 1 := by
    by_contra h
    have h2 : (2 : ℤ) ≤ q0 := by exact_mod_cast (by omega : 2 ≤ q0)
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ -((wn j : ℤ) - 2 * r j) - 2) (by linarith : (0 : ℤ) ≤ q0 - 2)]
  -- (p0, q0) in {0,1}^2 are all impossible
  have hβ0 : 0 < β := by linarith
  interval_cases hp : p0 <;> interval_cases hq : q0
  · push_cast at he0; linarith
  · push_cast at he0; linarith
  · push_cast at he0; linarith
  · push_cast at he0; apply hγ; linarith

/-- **Witness**: the hypotheses of `rational_of_vertex_eqs` are satisfiable (the triple `(pi/6, pi/6, 2pi/3)` with the three
vertices `(3,0,0)`, `(0,3,0)` (corners, `v = 1/2`) and `(0,0,3)` (`v = 2`)); the conclusion indeed holds. -/
theorem witness_vertex_eqs : ∃ a b : ℚ, Real.pi / 6 = a * Real.pi ∧ Real.pi / 6 = b * Real.pi := by
  have hpi := Real.pi_pos
  refine rational_of_vertex_eqs (ι := Fin 3) (Real.pi / 6) (Real.pi / 6) (2 * Real.pi / 3) (by positivity)
    le_rfl (by linarith) (by ring) (by intro h; linarith)
    ![3, 0, 0] ![0, 3, 0] ![0, 0, 3] ![1 / 2, 1 / 2, 2] ?_ ?_ ?_ ?_ ⟨0, rfl⟩
  · intro i; fin_cases i <;> simp
  · intro i; fin_cases i <;> simp <;> ring
  · simp [Fin.sum_univ_three]
  · simp [Fin.sum_univ_three]

end Erdos634.Laczkovich.L23C
