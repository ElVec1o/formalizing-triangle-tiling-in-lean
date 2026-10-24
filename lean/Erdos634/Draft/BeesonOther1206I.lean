import Mathlib
import Erdos634.Draft.TheoremPConditional
import Erdos634.Draft.LaczFormalBase
import Erdos634.Draft.BeesonMap22a

/-!
# Beeson TT-I (arXiv 1206.2231), Theorems 3, 5, 7: angle census, printed slips, conditional reduction

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.2231 Thms 3, 5, 7 and printed proofs), Beeson-Rosu, Laczkovich, Zhang, Herdt, Rosu, Paliy.
Formalization debt, not progress on the /goal outcomes.

What this file proves (no `sorry`):
* the ANGLE CENSUS of the proof of Thm 5 (right tile `(alpha, beta, pi/2)`, `alpha < beta`): with `u = alpha/pi`, corner counts `P, Q` of
  `alpha, beta` at the corners of ABC and no corner right angle (`R = 0`): `Q >= 4` impossible, `Q = 3` forces `P = 0, u = 1/6`,
  `Q = 2` forces `P = 2`, `Q = 1` forces `u = 1/(2(P-1))`, `Q = 0` forces `u = 1/P`; with a corner right angle (`R = 1`) and
  `P + Q >= 3`: `Q = 0` and `2 P u = 1`, and the vertex-V equation forces `P <= 5`.
* PRINTED SLIPS in that census (witnesses, all hypotheses of the printed step satisfied, printed conclusion false):
  `Q = 1` "m >= 4": `P = 4, u = 1/6, m = 3`; `Q = 1` "n/(P-2) is positive": `P = 5, u = 1/8, n = 0, m = 4, l = 1, k = 2`;
  `Q = 0` "beta = pi/3": `P = 10, u = 1/10` and `P = 8, u = 1/8`.  (The printed algebra `n = 2P - m(2-P)/P` for `l = 0, k = 2` is wrong; the
  correct relation is `2n + m(P-2) = 4P`.)  So the printed proof of Thm 5 has a gap in the cases `R = 0`, `Q <= 1`: the census alone leaves
  `alpha = pi/(2(P-1))` and `alpha = pi/P`, which the paper treats only for `pi/8` (Lemmas 22, 23) and `pi/10` (Lemma 24).
* the corner equation of an equilateral target for any right tile, and the printed omission in Thm 7: the isosceles right tile cannot tile
  an equilateral triangle (`equi_no_isosceles_right`; Beeson's proof of Thm 7 only treats the non-isosceles right tile via Thm 5).
* Prop definitions `TT1_Thm3`, `TT1_Thm5`, `TT1_Thm7_right` and the CONDITIONAL reduction `thm7_right_of_thm5`
  (Thm 5 as hypothesis; `TT1_Thm5 N` is a universally quantified claim, no witness for its conclusions beyond the trivial quadratic tiling).
Thm 3 (Lemma 21 + a 270-line nice-tiling argument) is NOT proved.
-/

namespace Erdos634.Draft.BeesonOther1206I

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.Draft.TheoremPConditional Erdos634.Draft.LaczFormal

/-! ## Angle census, `R = 0` (no corner of ABC is a right angle), `u = alpha/pi`, `beta/pi = 1/2 - u`. -/

theorem census_Q_ge4 (P Q : ℕ) (u : ℝ) (hu : u < 1 / 4) (h : P * u + Q * (1 / 2 - u) = 1)
    (hu0 : 0 < u) : Q < 4 := by
  by_contra hQ
  push_neg at hQ
  have hQ' : (4 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hP : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  nlinarith [mul_nonneg hP hu0.le, mul_le_mul_of_nonneg_right hQ' (by linarith : (0 : ℝ) ≤ 1 / 2 - u)]

theorem census_Q3 (P : ℕ) (u : ℝ) (hu : u < 1 / 4) (hu0 : 0 < u)
    (h : P * u + (3 : ℕ) * (1 / 2 - u) = 1) : P = 0 ∧ u = 1 / 6 := by
  push_cast at h
  have hP : P < 3 := by
    by_contra hP; push_neg at hP
    have : (3 : ℝ) ≤ P := by exact_mod_cast hP
    nlinarith
  interval_cases P <;> simp at h ⊢ <;> first | (constructor <;> linarith) | linarith

theorem census_Q2 (P : ℕ) (u : ℝ) (hu0 : 0 < u)
    (h : P * u + (2 : ℕ) * (1 / 2 - u) = 1) : P = 2 := by
  push_cast at h
  have : ((P : ℝ) - 2) * u = 0 := by linarith
  rcases mul_eq_zero.mp this with h1 | h1
  · exact_mod_cast (by linarith : (P : ℝ) = 2)
  · linarith

theorem census_Q1 (P : ℕ) (u : ℝ) (hu : u < 1 / 4) (hu0 : 0 < u)
    (h : P * u + (1 : ℕ) * (1 / 2 - u) = 1) : 4 ≤ P ∧ ((P : ℝ) - 1) * u = 1 / 2 := by
  push_cast at h
  refine ⟨?_, by linarith⟩
  by_contra hP; push_neg at hP
  have : (P : ℝ) ≤ 3 := by exact_mod_cast (by omega : P ≤ 3)
  nlinarith

theorem census_Q0 (P : ℕ) (u : ℝ) (hu : u < 1 / 4) (hu0 : 0 < u)
    (h : P * u + (0 : ℕ) * (1 / 2 - u) = 1) : 5 ≤ P ∧ (P : ℝ) * u = 1 := by
  push_cast at h
  refine ⟨?_, by linarith⟩
  by_contra hP; push_neg at hP
  have : (P : ℝ) ≤ 4 := by exact_mod_cast (by omega : P ≤ 4)
  nlinarith

/-! ## Printed slips of the census (witnesses). -/

/-- The data of a vertex `V` with more `beta` than `alpha` angles, as used by the printed proof. -/
def VertexOK (u : ℝ) (n m l k : ℕ) : Prop :=
  n < m ∧ (k = 1 ∨ k = 2) ∧ (n : ℝ) * u + m * (1 / 2 - u) + (l : ℝ) / 2 = k

/-- Printed "`Q = 1` gives `m >= 4`" (from `m - n >= P - 1 >= 3`, which only gives `m >= 3`): the 30-60-90 tile, `P = 4`, `m = 3`. -/
theorem slip_Q1_m_ge_4 :
    ∃ (P : ℕ) (u : ℝ) (n m l k : ℕ), 0 < u ∧ u < 1 / 4 + 1 / 12 ∧ P * u + (1 : ℕ) * (1 / 2 - u) = 1 ∧
      VertexOK u n m l k ∧ ¬ 4 ≤ m := by
  refine ⟨4, 1 / 6, 0, 3, 0, 1, by norm_num, by norm_num, by norm_num, ⟨by norm_num, Or.inl rfl, by norm_num⟩, by norm_num⟩

/-- Printed "`Q = 1`: `n/(P-2)` is positive, so `m < 4 - l`": for `n = 0` it is `0`; `P = 5`, `alpha = pi/8`, `n = 0, m = 4, l = 1, k = 2` is a vertex
(`4 * 3 pi/8 + pi/2 = 2 pi`) at which all printed constraints hold. -/
theorem slip_Q1_n_positive :
    ∃ (P : ℕ) (u : ℝ) (n m l k : ℕ), 0 < u ∧ u < 1 / 4 ∧ P * u + (1 : ℕ) * (1 / 2 - u) = 1 ∧
      VertexOK u n m l k ∧ 4 ≤ m ∧ n = 0 := by
  refine ⟨5, 1 / 8, 0, 4, 1, 2, by norm_num, by norm_num, by norm_num, ⟨by norm_num, Or.inr rfl, by norm_num⟩, by norm_num, rfl⟩

/-- Printed "`Q = 0` forces `beta = pi/3`" (via the wrong `n = 2P - m(2-P)/P`): `P = 10`, `alpha = pi/10`, five `beta = 2pi/5` make `2 pi`. -/
theorem slip_Q0_P10 :
    ∃ (P : ℕ) (u : ℝ) (n m l k : ℕ), 0 < u ∧ u < 1 / 4 ∧ P * u + (0 : ℕ) * (1 / 2 - u) = 1 ∧
      VertexOK u n m l k ∧ u ≠ 1 / 6 ∧ l = 0 ∧ k = 2 := by
  refine ⟨10, 1 / 10, 0, 5, 0, 2, by norm_num, by norm_num, by norm_num, ⟨by norm_num, Or.inr rfl, by norm_num⟩, by norm_num, rfl, rfl⟩

/-- Same, `P = 8` (`alpha = pi/8`, `beta = 3pi/8`, one `alpha` and five `beta` make `2 pi`). -/
theorem slip_Q0_P8 :
    ∃ (P : ℕ) (u : ℝ) (n m l k : ℕ), 0 < u ∧ u < 1 / 4 ∧ P * u + (0 : ℕ) * (1 / 2 - u) = 1 ∧
      VertexOK u n m l k ∧ u ≠ 1 / 6 ∧ l = 0 ∧ k = 2 := by
  refine ⟨8, 1 / 8, 1, 5, 0, 2, by norm_num, by norm_num, by norm_num, ⟨by norm_num, Or.inr rfl, by norm_num⟩, by norm_num, rfl, rfl⟩

/-- The correct relation at a `2 pi` vertex with `l = 0`, `Q = 0`, `u = 1/P`: `2n + m(P-2) = 4P` (printed: `n = 2P - m(2-P)/P`). -/
theorem Q0_relation (P : ℕ) (n m : ℕ) (hP : 0 < P) (u : ℝ) (hu : (P : ℝ) * u = 1)
    (h : (n : ℝ) * u + m * (1 / 2 - u) + ((0 : ℕ) : ℝ) / 2 = ((2 : ℕ) : ℝ)) : 2 * n + m * P = 4 * P + 2 * m := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  push_cast at h
  have h2 : (2 * n + m * P : ℝ) = 4 * P + 2 * m := by
    have h3 : ((n : ℝ) * u + m * (1 / 2 - u)) * P = 2 * P := by rw [show (n : ℝ) * u + m * (1 / 2 - u) = 2 by linarith]
    have e : ((n : ℝ) * u + m * (1 / 2 - u)) * P = n * (u * P) + m * P / 2 - m * (u * P) := by ring
    rw [e, mul_comm u, hu] at h3
    linarith
  exact_mod_cast h2

/-! ## Census with a right corner (`R = 1`), `u = alpha/pi`, printed (43). -/

theorem census_R1_split (P Q : ℕ) (u : ℝ) (hu : u < 1 / 4) (hu0 : 0 < u)
    (h : P * u + Q * (1 / 2 - u) = 1 / 2) (hPQ : 3 ≤ P + Q) : Q = 0 ∧ 3 ≤ P ∧ 2 * (P : ℝ) * u = 1 := by
  have h' : ((P : ℝ) - 1) * u + ((Q : ℝ) - 1) * (1 / 2 - u) = 0 := by linarith
  rcases Nat.eq_zero_or_pos P with hP0 | hP1
  · subst hP0
    have hQ : 3 ≤ Q := by omega
    have : (3 : ℝ) ≤ Q := by exact_mod_cast hQ
    simp at h'
    nlinarith
  · rcases Nat.eq_zero_or_pos Q with hQ0 | hQ1
    · subst hQ0
      have hP3 : 3 ≤ P := by omega
      refine ⟨rfl, hP3, ?_⟩
      simp at h; linarith
    · exfalso
      have a1 : (1 : ℝ) ≤ P := by exact_mod_cast hP1
      have a2 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ1
      have t1 : 0 ≤ ((P : ℝ) - 1) * u := mul_nonneg (by linarith) hu0.le
      have t2 : 0 ≤ ((Q : ℝ) - 1) * (1 / 2 - u) := mul_nonneg (by linarith) (by linarith)
      have e1 : ((P : ℝ) - 1) * u = 0 := by linarith
      have e2 : ((Q : ℝ) - 1) * (1 / 2 - u) = 0 := by linarith
      have f1 : (P : ℝ) = 1 := by
        rcases mul_eq_zero.mp e1 with h1 | h1
        · linarith
        · linarith
      have f2 : (Q : ℝ) = 1 := by
        rcases mul_eq_zero.mp e2 with h1 | h1
        · linarith
        · linarith
      have : P = 1 := by exact_mod_cast f1
      have : Q = 1 := by exact_mod_cast f2
      omega

/-- With a right corner and `Q = 0`: the vertex equation `n + m(P-1) + lP = 2kP` (printed (43) times `P`) with `m > n`, `k <= 2`
leaves only `P <= 5` (finitely many `alpha = pi/(2P)`: `pi/6, pi/8, pi/10`, matching the printed list). -/
theorem census_R1_vertex (P n m l k : ℤ) (hP : 3 ≤ P) (hn : 0 ≤ n) (hl : 0 ≤ l) (hk : k ≤ 2) (hnm : n < m)
    (h : n + m * (P - 1) + l * P = 2 * k * P) : P ≤ 5 := by
  have ht : P * (m + l - 2 * k) = m - n := by linarith
  have tpos : 0 < m + l - 2 * k := by
    by_contra hc; push_neg at hc
    nlinarith
  have hc : m ≤ (m + l - 2 * k) + 4 := by omega
  nlinarith

/-! ## Equilateral target and a right tile -/

variable {N : ℕ}

theorem corner_in_tile_angles (D : CongruentDissection N) {x y z : ℝ} (h : TileAngles D x y z) (k : Fin 3) :
    ∃ p q r : ℕ, (p : ℝ) * x + q * y + r * z = tA D k := by
  obtain ⟨u0, u1, u2, hu⟩ := target_vertex_decomp D k
  obtain ⟨σ, h0, h1, h2⟩ := h
  let nn : Fin 3 → ℕ := ![u0, u1, u2]
  have hsum : ∑ j : Fin 3, (nn j : ℝ) * mA D j = tA D k := by
    rw [Fin.sum_univ_three]; simpa [nn] using hu
  rw [← Equiv.sum_comp σ] at hsum
  rw [Fin.sum_univ_three] at hsum
  have e0 : mA D (σ 0) = x := h0
  have e1 : mA D (σ 1) = y := h1
  have e2 : mA D (σ 2) = z := h2
  rw [e0, e1, e2] at hsum
  exact ⟨nn (σ 0), nn (σ 1), nn (σ 2), hsum⟩

theorem tileAngles_sum (D : CongruentDissection N) {x y z : ℝ} (h : TileAngles D x y z) :
    x + y + z = Real.pi := by
  obtain ⟨σ, h0, h1, h2⟩ := h
  have hs := angleAt_sum D.model
  have hs' : ∑ j : Fin 3, D.model.angleAt j = Real.pi := by rw [Fin.sum_univ_three]; exact hs
  rw [← Equiv.sum_comp σ, Fin.sum_univ_three, h0, h1, h2] at hs'
  exact hs'

/-- **Printed omission in Thm 7.**  The isosceles right tile cannot tile an equilateral triangle: `pi/3 = (p+q) pi/4 + r pi/2` has no solution. -/
theorem equi_no_isosceles_right (D : CongruentDissection N) (hE : Equilateral D)
    (h : TileAngles D (Real.pi / 4) (Real.pi / 4) (Real.pi / 2)) : False := by
  obtain ⟨p, q, r, hpqr⟩ := corner_in_tile_angles D h 0
  have ht : tA D 0 = Real.pi / 3 := hE 0
  rw [ht] at hpqr
  have hpi := Real.pi_pos
  have h3 : ((p : ℝ) + q + 2 * r) * (Real.pi / 4) = Real.pi / 3 := by linarith
  have : (3 * (p + q + 2 * r) : ℝ) = 4 := by
    field_simp at h3
    nlinarith [h3]
  have h4 : 3 * (p + q + 2 * r) = 4 := by exact_mod_cast this
  omega

/-- **Corner of an equilateral target, any right tile.**  `pi/3 = p alpha + q beta` (no right angle fits in a `pi/3` corner). -/
theorem equi_corner_right (D : CongruentDissection N) (hE : Equilateral D) {a b : ℝ}
    (h : TileAngles D a b (Real.pi / 2)) (ha : 0 < a) (hb : 0 < b) :
    ∃ p q : ℕ, (p : ℝ) * a + q * b = Real.pi / 3 := by
  obtain ⟨p, q, r, hpqr⟩ := corner_in_tile_angles D h 0
  have ht : tA D 0 = Real.pi / 3 := hE 0
  rw [ht] at hpqr
  have hpi := Real.pi_pos
  have hr : r = 0 := by
    by_contra hr
    have : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr
    nlinarith [mul_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p) ha.le, mul_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q) hb.le]
  subst hr
  exact ⟨p, q, by simpa using hpqr⟩

/-! ## The three statements (Prop definitions; nothing here asserts them) -/

/-- **TT-I Theorem 3** (printed): isosceles ABC (base angles `t`, apex `pi - 2t`) `N`-tiled by a right triangle similar to half of ABC
(angles `t, pi/2 - t, pi/2`), `t` irrational multiple of `pi`: `N/2` is a sum of two integer squares (a square included). -/
def TT1_Thm3 (N : ℕ) : Prop :=
  ∀ (D : CongruentDissection N) (t : ℝ), 0 < t → t < Real.pi / 2 → IrrPi t →
    TileAngles D t (Real.pi / 2 - t) (Real.pi / 2) → TgtAngles D t t (Real.pi - 2 * t) →
    ∃ x y : ℕ, N = 2 * (x ^ 2 + y ^ 2)

/-- **TT-I Theorem 5** (printed, angle form): `N`-tiling of ABC by a non-isosceles right tile `(a, b, pi/2)`:
(i) ABC similar to T; (ii) ABC isosceles with T half of it; (iii) equilateral, `a` or `b` is `pi/6`, `N = 6 k^2`. -/
def TT1_Thm5 (N : ℕ) : Prop :=
  ∀ (D : CongruentDissection N) (a b : ℝ), TileAngles D a b (Real.pi / 2) → a ≠ b →
    SimilarTM D ∨ (∃ t : ℝ, (t = a ∨ t = b) ∧ TgtAngles D t t (Real.pi - 2 * t)) ∨
      (Equilateral D ∧ (a = Real.pi / 6 ∨ b = Real.pi / 6) ∧ ∃ k : ℕ, N = 6 * k ^ 2)

/-- **TT-I Theorem 7, right-tile clause**: an equilateral triangle has no `N`-tiling by a right triangle with `alpha != pi/6`. -/
def TT1_Thm7_right (N : ℕ) : Prop :=
  ∀ (D : CongruentDissection N) (a b : ℝ), 0 < a → 0 < b → Equilateral D → TileAngles D a b (Real.pi / 2) →
    a = Real.pi / 6 ∨ b = Real.pi / 6

/-- **Conditional reduction (Thm 5 ==> Thm 7 right clause)**, plus the printed-omitted isosceles right tile (proved above, unconditionally). -/
theorem thm7_right_of_thm5 (h5 : TT1_Thm5 N) : TT1_Thm7_right N := by
  intro D a b ha hb hE hT
  have hsum := tileAngles_sum D hT
  have hpi := Real.pi_pos
  by_cases hab : a = b
  · exfalso
    subst hab
    have : a = Real.pi / 4 := by linarith
    subst this
    exact equi_no_isosceles_right D hE hT
  · rcases h5 D a b hT hab with hS | ⟨t, ht, hTg⟩ | ⟨-, h6, -⟩
    · exfalso
      obtain ⟨μ, τ, hτ⟩ := hS
      obtain ⟨σ, h0, h1, h2⟩ := hT
      have e : D.target.angleAt (τ.symm (σ 2)) = Real.pi / 2 := by
        rw [(hτ _).1]; simpa using h2
      have := hE (τ.symm (σ 2))
      rw [e] at this
      linarith
    · obtain ⟨σ, g0, g1, g2⟩ := hTg
      have hq : D.target.angleAt (σ 0) = Real.pi / 3 := hE (σ 0)
      rw [g0] at hq
      rcases ht with rfl | rfl
      · right; linarith
      · left; linarith
    · exact h6

/-! ## Sanity values on the known tilings (right tile or not) -/

/-- Pythagoras fails for the tiles `(2,3,4)`, `(6,5,9)`, `(3,5,7)` of the known tilings: none has a right angle, so Thms 3, 5, 7 do not
apply to them (consistent, no contradiction). -/
theorem known_tiles_not_right :
    (2 ^ 2 + 3 ^ 2 ≠ 4 ^ 2) ∧ (6 ^ 2 + 5 ^ 2 ≠ 9 ^ 2) ∧ (3 ^ 2 + 5 ^ 2 ≠ 7 ^ 2) := by decide

end Erdos634.Draft.BeesonOther1206I

#print axioms Erdos634.Draft.BeesonOther1206I.census_Q3
#print axioms Erdos634.Draft.BeesonOther1206I.census_R1_split
#print axioms Erdos634.Draft.BeesonOther1206I.census_R1_vertex
#print axioms Erdos634.Draft.BeesonOther1206I.Q0_relation
#print axioms Erdos634.Draft.BeesonOther1206I.slip_Q0_P10
#print axioms Erdos634.Draft.BeesonOther1206I.equi_no_isosceles_right
#print axioms Erdos634.Draft.BeesonOther1206I.thm7_right_of_thm5
