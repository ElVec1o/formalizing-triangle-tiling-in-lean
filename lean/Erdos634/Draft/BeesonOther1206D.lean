import Mathlib

/-!
# Beeson, Triangle tiling II (arXiv 1206.2230), Lemmas 21, 22, 23 (the `P+Q+R` census)

NOTE / UNAUDITED.  2026-10-24.  Credit: Beeson (statements, printed proofs); Laczkovich, Zhang, Herdt, Rosu, Paliy
for the surrounding project.  Formalization debt, not progress on the /goal outcomes.

Model (Beeson Sect. 8): tile angles `α < β < γ`, `α+β+γ = π`; the three vertices `i` of `ABC` carry
`(p i, q i, r i)` copies of `α, β, γ` (each vertex at least one); vertex angle `θ i = p i α + q i β + r i γ`,
`Σ θ i = π`; `P = Σ p`, `Q = Σ q`, `R = Σ r`.  Non-similarity: the multiset of vertex angles differs from `{α,β,γ}`.

* `l22`   (Lemma 22): `R ≤ 1`.  VERIFIED as printed (pure arithmetic).
* `l23`   (Lemma 23): `R = 1`, `P+Q+R ≥ 5` (or just `¬(P=1 ∧ Q=1)`) gives `Q = 0` and `β = (P-1) α`.
* `l21`   (Lemma 21): `P+Q+R ≥ 5` is proved here ONLY under the extra hypothesis that `ABC` is scalene.  The printed
  proof ("two unsplit vertices give two angles of `T` equal to angles of `ABC`") silently needs the two unsplit
  vertices to carry DIFFERENT tile angles; if they carry the same angle, `ABC` is isosceles and the proof does not
  apply.  `l21_printed_fails_right` (equilateral = 2 copies of 30-60-90; `T` right, outside the paper's standing
  assumption "T is not a right triangle") and `l21_arith_fails_nonright` (angle arithmetic alone, non-right `T`,
  `ABC` isosceles) show the printed statement is NOT an arithmetic consequence of its hypotheses; whether the
  second is geometrically realizable is NOT decided here.  So `l21` printed = HAS A GAP (not proved as printed).
* Tests on the known tilings: `w143`, `w44_99`, `w189`, `w77` (vertex-count patterns of the targets, tile angles
  satisfying the same linear relations; the actual irrational angle values are not needed): `P+Q+R = 6, 5, 5, 5`,
  `R = 0`, so L22 holds and L23 is vacuous; `P+Q+R = 5` is attained (L21 sharp).
-/

namespace Erdos634.BeesonOther1206D

open Real

/-- Multiset reorderings (count proof). -/
lemma ms_a (a b c : ℝ) : a ::ₘ b ::ₘ {c} = a ::ₘ c ::ₘ {b} := by
  ext t; simp [Multiset.count_cons, Multiset.count_singleton]; split_ifs <;> omega

lemma ms_b (a b c : ℝ) : a ::ₘ b ::ₘ {c} = b ::ₘ a ::ₘ {c} := by
  ext t; simp [Multiset.count_cons, Multiset.count_singleton]; split_ifs <;> omega

lemma ms_c (a b c : ℝ) : a ::ₘ b ::ₘ {c} = b ::ₘ c ::ₘ {a} := by
  ext t; simp [Multiset.count_cons, Multiset.count_singleton]; split_ifs <;> omega

/-- Unsplit vertex angle is a tile angle. -/
lemma unsplit_mem (α β γ : ℝ) (p q r : ℕ) (h : p + q + r = 1) :
    (p * α + q * β + r * γ : ℝ) = α ∨ (p * α + q * β + r * γ : ℝ) = β ∨ (p * α + q * β + r * γ : ℝ) = γ := by
  have : (p = 1 ∧ q = 0 ∧ r = 0) ∨ (p = 0 ∧ q = 1 ∧ r = 0) ∨ (p = 0 ∧ q = 0 ∧ r = 1) := by omega
  rcases this with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> subst h1 h2 h3 <;> simp

/-- Two unsplit vertices of different tile angle force `ABC` to have the angles of `T`. -/
lemma two_unsplit (α β γ x y z : ℝ) (hs : α + β + γ = π) (hz : x + y + z = π)
    (hx : x = α ∨ x = β ∨ x = γ) (hy : y = α ∨ y = β ∨ y = γ) (hxy : x ≠ y) :
    (x ::ₘ y ::ₘ {z} : Multiset ℝ) = α ::ₘ β ::ₘ {γ} := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact absurd rfl hxy
  · have : z = γ := by linarith
    subst this; rfl
  · have : z = β := by linarith
    subst this; ext t; simp [Multiset.count_cons, Multiset.count_singleton]; split_ifs <;> omega
  · have : z = γ := by linarith
    subst this; ext t; simp [Multiset.count_cons, Multiset.count_singleton]; split_ifs <;> omega
  · exact absurd rfl hxy
  · have : z = α := by linarith
    subst this; ext t; simp [Multiset.count_cons, Multiset.count_singleton]; split_ifs <;> omega
  · have : z = β := by linarith
    subst this; ext t; simp [Multiset.count_cons, Multiset.count_singleton]; split_ifs <;> omega
  · have : z = α := by linarith
    subst this; ext t; simp [Multiset.count_cons, Multiset.count_singleton]; split_ifs <;> omega
  · exact absurd rfl hxy

/-- **Lemma 22** (Beeson TT-II): `R < 2`, as printed. -/
theorem l22 (α β γ : ℝ) (P Q R : ℕ) (h0 : 0 < α) (h1 : α < β) (h2 : β < γ) (hs : α + β + γ = π)
    (hpqr : (P : ℝ) * α + Q * β + R * γ = π) (hne : 3 ≤ P + Q + R) : R ≤ 1 := by
  by_contra hR
  push Not at hR
  have hR2 : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hγ : π < 3 * γ := by linarith
  have hkey : ((P : ℝ) - 1) * α + ((Q : ℝ) - 1) * β + ((R : ℝ) - 1) * γ = 0 := by linarith
  rcases Nat.eq_zero_or_pos P with hP | hP <;> rcases Nat.eq_zero_or_pos Q with hQ | hQ
  · subst hP; subst hQ
    have : (3 : ℝ) ≤ R := by exact_mod_cast (by omega : 3 ≤ R)
    simp at hpqr; nlinarith
  · subst hP
    have hq : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    simp at hkey; nlinarith
  · subst hQ
    have hp : (1 : ℝ) ≤ P := by exact_mod_cast hP
    simp at hkey; nlinarith
  · have hp : (1 : ℝ) ≤ P := by exact_mod_cast hP
    have hq : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    nlinarith

/-- **Lemma 23** (Beeson TT-II), core: `R = 1` and not `P = Q = 1`. -/
theorem l23_core (α β γ : ℝ) (P Q : ℕ) (h0 : 0 < α) (h1 : α < β) (hs : α + β + γ = π)
    (hpqr : (P : ℝ) * α + Q * β + 1 * γ = π) (hne : ¬ (P = 1 ∧ Q = 1)) :
    Q = 0 ∧ β = ((P : ℝ) - 1) * α := by
  have hkey : ((P : ℝ) - 1) * α + ((Q : ℝ) - 1) * β = 0 := by linarith
  rcases Nat.eq_zero_or_pos P with hP | hP <;> rcases Nat.eq_zero_or_pos Q with hQ | hQ
  · subst hP; subst hQ; simp at hkey; linarith
  · subst hP
    have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    rcases Nat.lt_or_ge Q 2 with h | h
    · have : Q = 1 := by omega
      subst this; simp at hkey; linarith
    · have : (2 : ℝ) ≤ Q := by exact_mod_cast h
      simp at hkey; nlinarith
  · subst hQ
    exact ⟨rfl, by simp at hkey; linarith⟩
  · exfalso
    have hp : (1 : ℝ) ≤ P := by exact_mod_cast hP
    have hq : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    have a1 : ((P : ℝ) - 1) * α = 0 := by nlinarith
    have a2 : ((Q : ℝ) - 1) * β = 0 := by nlinarith
    have b1 : (P : ℝ) = 1 := by
      rcases mul_eq_zero.mp a1 with h | h <;> [linarith; linarith]
    have b2 : (Q : ℝ) = 1 := by
      rcases mul_eq_zero.mp a2 with h | h <;> [linarith; linarith]
    exact hne ⟨by exact_mod_cast b1, by exact_mod_cast b2⟩

/-- **Lemma 23** as printed (from the printed Lemma 21 conclusion `P+Q+R ≥ 5`). -/
theorem l23 (α β γ : ℝ) (P Q : ℕ) (h0 : 0 < α) (h1 : α < β) (hs : α + β + γ = π)
    (hpqr : (P : ℝ) * α + Q * β + 1 * γ = π) (h5 : 5 ≤ P + Q + 1) :
    Q = 0 ∧ β = ((P : ℝ) - 1) * α :=
  l23_core α β γ P Q h0 h1 hs hpqr (by omega)

/-! ### Lemma 21 under the scalene hypothesis -/

/-- Config: three vertices with tile-angle counts. -/
def theta (α β γ : ℝ) (p q r : Fin 3 → ℕ) (i : Fin 3) : ℝ := p i * α + q i * β + r i * γ

/-- **Lemma 21, repaired**: if `ABC` is scalene and not similar to `T`, then `P+Q+R ≥ 5`. -/
theorem l21 (α β γ : ℝ) (p q r : Fin 3 → ℕ) (hs : α + β + γ = π)
    (hne : ∀ i, 1 ≤ p i + q i + r i)
    (htot : theta α β γ p q r 0 + theta α β γ p q r 1 + theta α β γ p q r 2 = π)
    (hscal : theta α β γ p q r 0 ≠ theta α β γ p q r 1 ∧ theta α β γ p q r 0 ≠ theta α β γ p q r 2 ∧
      theta α β γ p q r 1 ≠ theta α β γ p q r 2)
    (hns : ¬ ((theta α β γ p q r 0 ::ₘ theta α β γ p q r 1 ::ₘ {theta α β γ p q r 2} : Multiset ℝ) =
      α ::ₘ β ::ₘ {γ})) :
    5 ≤ (p 0 + q 0 + r 0) + (p 1 + q 1 + r 1) + (p 2 + q 2 + r 2) := by
  obtain ⟨s01, s02, s12⟩ := hscal
  have n0 := hne 0
  have n1 := hne 1
  have n2 := hne 2
  have u01 : ¬ (p 0 + q 0 + r 0 = 1 ∧ p 1 + q 1 + r 1 = 1) := by
    rintro ⟨a, b⟩
    exact hns (two_unsplit α β γ _ _ _ hs htot (unsplit_mem α β γ _ _ _ a) (unsplit_mem α β γ _ _ _ b) s01)
  have u02 : ¬ (p 0 + q 0 + r 0 = 1 ∧ p 2 + q 2 + r 2 = 1) := by
    rintro ⟨a, b⟩
    apply hns
    have := two_unsplit α β γ (theta α β γ p q r 0) (theta α β γ p q r 2) (theta α β γ p q r 1) hs
      (by linarith) (unsplit_mem α β γ _ _ _ a) (unsplit_mem α β γ _ _ _ b) s02
    exact (ms_a _ _ _).trans this
  have u12 : ¬ (p 1 + q 1 + r 1 = 1 ∧ p 2 + q 2 + r 2 = 1) := by
    rintro ⟨a, b⟩
    apply hns
    have := two_unsplit α β γ (theta α β γ p q r 1) (theta α β γ p q r 2) (theta α β γ p q r 0) hs
      (by linarith) (unsplit_mem α β γ _ _ _ a) (unsplit_mem α β γ _ _ _ b) s12
    exact (ms_c _ _ _).trans this
  omega

/-! ### The printed Lemma 21 does not follow from arithmetic alone -/

/-- Equilateral triangle = 2 copies of the 30-60-90 tile: `P+Q+R = 4 < 5`.  `T` is right (outside the standing
assumption of the paper); `ABC` is isosceles. -/
theorem l21_printed_fails_right :
    ∃ (α β γ : ℝ) (p q r : Fin 3 → ℕ), α < β ∧ β < γ ∧ α + β + γ = π ∧ 0 < α ∧
      theta α β γ p q r 0 + theta α β γ p q r 1 + theta α β γ p q r 2 = π ∧
      (∀ i, 1 ≤ p i + q i + r i) ∧
      ¬ ((theta α β γ p q r 0 ::ₘ theta α β γ p q r 1 ::ₘ {theta α β γ p q r 2} : Multiset ℝ) =
        α ::ₘ β ::ₘ {γ}) ∧
      (p 0 + q 0 + r 0) + (p 1 + q 1 + r 1) + (p 2 + q 2 + r 2) < 5 := by
  have hp := Real.pi_pos
  refine ⟨π / 6, π / 3, π / 2, ![2, 0, 0], ![0, 1, 1], ![0, 0, 0], by linarith, by linarith, by ring, by linarith,
    ?_, ?_, ?_, ?_⟩
  · simp [theta]; ring_nf
  · intro i; fin_cases i <;> simp
  · intro h
    have : (π / 2 : ℝ) ∈ (π / 6 ::ₘ π / 3 ::ₘ {π / 2} : Multiset ℝ) := by simp
    rw [← h] at this
    simp [theta, Multiset.mem_cons] at this
    try (first | (rcases this with h | h | h <;> linarith) | (rcases this with h | h <;> linarith) | linarith)
  · simp

/-- Angle arithmetic alone, `T` NOT right: `T = (π/8, π/4, 5π/8)`, `ABC` isosceles `(π/8, π/8, 3π/4)` with vertex
counts `(1,0,0), (1,0,0), (1,0,1)`: `P+Q+R = 4 < 5`.  Geometric realizability is NOT claimed. -/
theorem l21_arith_fails_nonright :
    ∃ (α β γ : ℝ) (p q r : Fin 3 → ℕ), α < β ∧ β < γ ∧ α + β + γ = π ∧ 0 < α ∧ γ ≠ π / 2 ∧
      theta α β γ p q r 0 + theta α β γ p q r 1 + theta α β γ p q r 2 = π ∧
      (∀ i, 1 ≤ p i + q i + r i) ∧
      ¬ ((theta α β γ p q r 0 ::ₘ theta α β γ p q r 1 ::ₘ {theta α β γ p q r 2} : Multiset ℝ) =
        α ::ₘ β ::ₘ {γ}) ∧
      (p 0 + q 0 + r 0) + (p 1 + q 1 + r 1) + (p 2 + q 2 + r 2) < 5 := by
  have hp := Real.pi_pos
  refine ⟨π / 8, π / 4, 5 * π / 8, ![1, 1, 1], ![0, 0, 0], ![0, 0, 1], by linarith, by linarith, by ring,
    by linarith, by intro h; linarith, ?_, ?_, ?_, ?_⟩
  · simp [theta]; ring_nf
  · intro i; fin_cases i <;> simp
  · intro h
    have : (5 * π / 8 : ℝ) ∈ (π / 8 ::ₘ π / 4 ::ₘ {5 * π / 8} : Multiset ℝ) := by simp
    rw [← h] at this
    simp [theta, Multiset.mem_cons] at this
    try (first | (rcases this with h | h | h <;> linarith) | (rcases this with h | h <;> linarith) | linarith)
  · simp

/-! ### Tests on the known tilings (vertex-count patterns of the targets) -/

/-- N = 143, tile (3,5,7): target angles `(2α, 2β, α+β)`, `γ = 2π/3`, `α+β = π/3`: `(P,Q,R) = (3,3,0)`. -/
theorem w143 : ∃ (α β γ : ℝ) (p q r : Fin 3 → ℕ), 0 < α ∧ α < β ∧ β < γ ∧ α + β + γ = π ∧
    γ = 2 * π / 3 ∧ theta α β γ p q r 0 + theta α β γ p q r 1 + theta α β γ p q r 2 = π ∧
    p 0 + p 1 + p 2 = 3 ∧ q 0 + q 1 + q 2 = 3 ∧ r 0 + r 1 + r 2 = 0 := by
  have hp := Real.pi_pos
  refine ⟨π / 8, 5 * π / 24, 2 * π / 3, ![2, 0, 1], ![0, 2, 1], ![0, 0, 0], by linarith, by linarith,
    by linarith, by ring, rfl, ?_, by simp [Fin.sum_univ_three], by simp [Fin.sum_univ_three],
    by simp [Fin.sum_univ_three]⟩
  simp [theta, Fin.sum_univ_three]; ring_nf

/-- Family `3a + 2b = π` (tile angles `a, b, 2a+b`), with `a < b`.  `N = 44, 99`: target `(b, b, 3a)`. -/
theorem w44_99 : ∃ (α β γ : ℝ) (p q r : Fin 3 → ℕ), 0 < α ∧ α < β ∧ β < γ ∧ α + β + γ = π ∧
    3 * α + 2 * β = π ∧ theta α β γ p q r 0 + theta α β γ p q r 1 + theta α β γ p q r 2 = π ∧
    p 0 + p 1 + p 2 = 3 ∧ q 0 + q 1 + q 2 = 2 ∧ r 0 + r 1 + r 2 = 0 := by
  have hp := Real.pi_pos
  refine ⟨π / 8, 5 * π / 16, 9 * π / 16, ![0, 0, 3], ![1, 1, 0], ![0, 0, 0], by linarith, by linarith,
    by linarith, by ring, by ring, ?_, by simp [Fin.sum_univ_three], by simp [Fin.sum_univ_three],
    by simp [Fin.sum_univ_three]⟩
  simp [theta, Fin.sum_univ_three]; ring_nf

/-- `N = 189`: target `(a, a, a+2b)`. -/
theorem w189 : ∃ (α β γ : ℝ) (p q r : Fin 3 → ℕ), 0 < α ∧ α < β ∧ β < γ ∧ α + β + γ = π ∧
    3 * α + 2 * β = π ∧ theta α β γ p q r 0 + theta α β γ p q r 1 + theta α β γ p q r 2 = π ∧
    p 0 + p 1 + p 2 = 3 ∧ q 0 + q 1 + q 2 = 2 ∧ r 0 + r 1 + r 2 = 0 := by
  have hp := Real.pi_pos
  refine ⟨π / 8, 5 * π / 16, 9 * π / 16, ![1, 1, 1], ![0, 0, 2], ![0, 0, 0], by linarith, by linarith,
    by linarith, by ring, by ring, ?_, by simp [Fin.sum_univ_three], by simp [Fin.sum_univ_three],
    by simp [Fin.sum_univ_three]⟩
  simp [theta, Fin.sum_univ_three]; ring_nf

/-- `N = 77`: target `(a, 2a, 2b)`. -/
theorem w77 : ∃ (α β γ : ℝ) (p q r : Fin 3 → ℕ), 0 < α ∧ α < β ∧ β < γ ∧ α + β + γ = π ∧
    3 * α + 2 * β = π ∧ theta α β γ p q r 0 + theta α β γ p q r 1 + theta α β γ p q r 2 = π ∧
    p 0 + p 1 + p 2 = 3 ∧ q 0 + q 1 + q 2 = 2 ∧ r 0 + r 1 + r 2 = 0 := by
  have hp := Real.pi_pos
  refine ⟨π / 8, 5 * π / 16, 9 * π / 16, ![1, 2, 0], ![0, 0, 2], ![0, 0, 0], by linarith, by linarith,
    by linarith, by ring, by ring, ?_, by simp [Fin.sum_univ_three], by simp [Fin.sum_univ_three],
    by simp [Fin.sum_univ_three]⟩
  simp [theta, Fin.sum_univ_three]; ring_nf

#print axioms two_unsplit
#print axioms l22
#print axioms l23_core
#print axioms l23
#print axioms l21
#print axioms l21_printed_fails_right
#print axioms l21_arith_fails_nonright
#print axioms w143
#print axioms w44_99
#print axioms w189
#print axioms w77

end Erdos634.BeesonOther1206D
