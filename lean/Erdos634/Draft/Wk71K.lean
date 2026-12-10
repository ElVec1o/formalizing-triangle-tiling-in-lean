import Mathlib
import Erdos634.Draft.Wk71J
import Erdos634.Draft.Wk70B
import Erdos634.Draft.Wk69K

/-!
# Wk71K: the printed statements DCG 48 (2012), Theorem 2.1 existence (ii) and (iii), with the regularity clause, all `gamma` (item 15e, atom G8b)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, Theorem 2.1 (ii), (iii) and the existence discussion on pp. 333-335; Discrete Math. 140 (1995) Lemmas 2.1, 2.2; DCG 19 (1998) Lemma 8),
Beeson, Beeson-Zhang.

PRINTED (p. 334-335): the cases (ii), (iii) of Theorem 2.1 have an existence half: if `A` is a rational polygon with `N - 2` angles `gamma` ((ii)) resp. `alpha + beta` ((iii)), the other two angles integer multiples of
`alpha + beta` resp. `gamma`, and `sin alpha`, `sin beta`, `sin gamma` pairwise commensurable, then `A` has a regular tiling with congruent triangles of angles `alpha, beta, gamma`.
LEAN.  `exist_ii_printed`, `exist_iii_printed`: for `alpha, beta, gamma > 0`, `alpha + beta + gamma = pi`, `Comm (sin alpha) (sin gamma)`, `Comm (sin beta) (sin gamma)` (pairwise commensurable follows), `P` rational with the
angle clauses, there is a `PolyTiling N M` of `P` with `RegularPQ T.C` and `shape T.C = {alpha, beta, gamma}`; no restriction on `gamma` (`gamma = pi/2`: `Wk70`, a rectangle; `gamma != pi/2`: `Wk71J`).
Witnesses: the 3-7-8 triple (`alpha = arcsin (3 sqrt 3 / 14)`, `beta = 2 pi/3 - alpha`, `gamma = pi/3`, `sin alpha : sin beta : sin gamma = 3 : 8 : 7`, `alpha != beta`) on the 120/60 rhombus ((ii)) and on the regular hexagon ((iii)):
`exist_ii_witness_378`, `exist_iii_witness_378`; the 3-4-5 rectangle for `gamma = pi/2` is `Wk70.exist_ii_halfpi_witness`.  Control: `comm_fails_30_60_90` (the 30-60-90 triangle violates the commensurability hypothesis).
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.Laczkovich9z6 Erdos634.Laczkovich9y
open scoped Classical

namespace Erdos634.Draft.Wk71

/-- **Theorem 2.1 existence (ii), as printed, with regularity, all `gamma`.** -/
theorem exist_ii_printed {M : ℕ} [NeZero M] (P : ConvPoly M) {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hs : α + β + γ = Real.pi)
    (h1 : Comm (Real.sin α) (Real.sin γ)) (h2 : Comm (Real.sin β) (Real.sin γ))
    (hrat : RationalPoly P) (i j : Fin M) (hij : i ≠ j) (hang : ∀ k, k ≠ i → k ≠ j → P.angle k = γ) (m n : ℕ)
    (hi : P.angle i = m * (α + β)) (hj : P.angle j = n * (α + β)) :
    ∃ (N : ℕ) (T : PolyTiling N M), T.P = P ∧ RegularPQ T.C ∧ shape T.C = ({α, β, γ} : Multiset ℝ) := by
  by_cases hγ2 : γ = Real.pi / 2
  · exact Erdos634.Draft.Wk70.exist_ii_halfpi P hα hβ hs h1 h2 hγ2 hrat i j hij hang m n hi hj
  · obtain ⟨N, T, a, b, c, -⟩ := exist_ii_reg P hα hβ hγ hs h1 h2 hγ2 hrat i j hij hang m n hi hj
    exact ⟨N, T, a, b, c⟩

/-- **Theorem 2.1 existence (iii), as printed, with regularity, all `gamma`.** -/
theorem exist_iii_printed {M : ℕ} [NeZero M] (P : ConvPoly M) {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hs : α + β + γ = Real.pi)
    (h1 : Comm (Real.sin α) (Real.sin γ)) (h2 : Comm (Real.sin β) (Real.sin γ))
    (hrat : RationalPoly P) (i j : Fin M) (hij : i ≠ j) (hang : ∀ k, k ≠ i → k ≠ j → P.angle k = α + β) (m n : ℕ)
    (hi : P.angle i = m * γ) (hj : P.angle j = n * γ) :
    ∃ (N : ℕ) (T : PolyTiling N M), T.P = P ∧ RegularPQ T.C ∧ shape T.C = ({α, β, γ} : Multiset ℝ) := by
  by_cases hγ2 : γ = Real.pi / 2
  · exact Erdos634.Draft.Wk70.exist_iii_halfpi P hα hβ hs h1 h2 hγ2 hrat i j hij hang m n hi hj
  · obtain ⟨N, T, a, b, c, -⟩ := exist_iii_reg P hα hβ hγ hs h1 h2 hγ2 hrat i j hij hang m n hi hj
    exact ⟨N, T, a, b, c⟩

/-! ### the 3-7-8 triple -/

theorem sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

theorem sin_378 : Real.sin (Real.arcsin (3 * Real.sqrt 3 / 14)) = 3 * Real.sqrt 3 / 14 := by
  have h3 := sqrt3_sq
  have h0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hlt : Real.sqrt 3 < 2 := by nlinarith
  exact Real.sin_arcsin (by nlinarith) (by nlinarith)

theorem cos_378 : Real.cos (Real.arcsin (3 * Real.sqrt 3 / 14)) = 13 / 14 := by
  have h3 := sqrt3_sq
  rw [Real.cos_arcsin]
  have : 1 - (3 * Real.sqrt 3 / 14) ^ 2 = (13 / 14) ^ 2 := by nlinarith
  rw [this, Real.sqrt_sq (by norm_num)]

/-- the triple `(alpha, beta, gamma) = (arcsin (3 sqrt 3 / 14), 2 pi/3 - alpha, pi/3)`: sines `3 : 8 : 7` times `sqrt 3 / 14`, all hypotheses of the printed statements hold, `gamma != pi/2`, `alpha != beta` -/
theorem triple_378 : ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = Real.pi ∧ Comm (Real.sin α) (Real.sin γ) ∧
    Comm (Real.sin β) (Real.sin γ) ∧ γ = Real.pi / 3 ∧ α + β = 2 * Real.pi / 3 ∧ Real.sin α ≠ Real.sin β := by
  have h3 := sqrt3_sq
  have h0 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hp := Real.pi_pos
  set α : ℝ := Real.arcsin (3 * Real.sqrt 3 / 14) with hα
  have sa : Real.sin α = 3 * Real.sqrt 3 / 14 := sin_378
  have ca : Real.cos α = 13 / 14 := cos_378
  have hα0 : 0 < α := Real.arcsin_pos.mpr (by positivity)
  have hα1 : α < Real.pi / 2 := by
    rw [hα]; exact Real.arcsin_lt_pi_div_two.mpr (by nlinarith)
  have sb : Real.sin (2 * Real.pi / 3 - α) = 4 * Real.sqrt 3 / 7 := by
    have e : 2 * Real.pi / 3 - α = Real.pi - (Real.pi / 3 + α) := by ring
    rw [e, Real.sin_pi_sub, Real.sin_add, Real.sin_pi_div_three, Real.cos_pi_div_three, sa, ca]
    ring
  have sg : Real.sin (Real.pi / 3) = Real.sqrt 3 / 2 := Real.sin_pi_div_three
  refine ⟨α, 2 * Real.pi / 3 - α, Real.pi / 3, hα0, by linarith, by positivity, by ring, ⟨7, 3, by norm_num, by norm_num, ?_⟩,
    ⟨7, 8, by norm_num, by norm_num, ?_⟩, rfl, by ring, ?_⟩
  · rw [sa, sg]; push_cast; ring
  · rw [sb, sg]; push_cast; ring
  · rw [sa, sb]; intro h; nlinarith

/-- **witness (ii)**: the 120/60 rhombus tiled regularly by the 3-7-8 triangle (angles `alpha != beta`, `gamma = pi/3`) -/
theorem exist_ii_witness_378 : ∃ (α β γ : ℝ) (N : ℕ) (T : PolyTiling N 4), 0 < α ∧ 0 < β ∧ α ≠ β ∧ γ = Real.pi / 3 ∧
    T.P = rhomb.P ∧ RegularPQ T.C ∧ shape T.C = ({α, β, γ} : Multiset ℝ) := by
  obtain ⟨α, β, γ, hα, hβ, hγ, hs, h1, h2, hg, hab, hne⟩ := triple_378
  obtain ⟨a0, a1, a2, a3⟩ := Erdos634.Draft.Wk69.rhomb_angle_exact
  have hp := Real.pi_pos
  have hαβ : α ≠ β := fun h => hne (by rw [h])
  obtain ⟨N, T, hT, hr, hsh⟩ := exist_ii_printed rhomb.P hα hβ hγ hs h1 h2 rhomb_rational 0 2 (by decide) (m := 1) (n := 1)
    (by
      intro k hk0 hk2
      fin_cases k
      · exact absurd rfl hk0
      · exact a1.trans hg.symm
      · exact absurd rfl hk2
      · exact a3.trans hg.symm)
    (by rw [a0, hab]; push_cast; ring) (by rw [a2, hab]; push_cast; ring)
  exact ⟨α, β, γ, N, T, hα, hβ, hαβ, hg, hT, hr, hsh⟩

/-- **witness (iii)**: the regular hexagon tiled regularly by the 3-7-8 triangle -/
theorem exist_iii_witness_378 : ∃ (α β γ : ℝ) (N : ℕ) (T : PolyTiling N 6), 0 < α ∧ 0 < β ∧ α ≠ β ∧ γ = Real.pi / 3 ∧
    T.P = Erdos634.Draft.Wk53.hexC ∧ RegularPQ T.C ∧ shape T.C = ({α, β, γ} : Multiset ℝ) := by
  obtain ⟨α, β, γ, hα, hβ, hγ, hs, h1, h2, hg, hab, hne⟩ := triple_378
  have hp := Real.pi_pos
  have hαβ : α ≠ β := fun h => hne (by rw [h])
  obtain ⟨N, T, hT, hr, hsh⟩ := exist_iii_printed Erdos634.Draft.Wk53.hexC hα hβ hγ hs h1 h2 Erdos634.Draft.Wk68.hexC_rational 0 1 (by decide)
    (m := 2) (n := 2)
    (fun k _ _ => by rw [Erdos634.Draft.Wk68.hexC_angle, hab])
    (by rw [Erdos634.Draft.Wk68.hexC_angle, hg]; push_cast; ring) (by rw [Erdos634.Draft.Wk68.hexC_angle, hg]; push_cast; ring)
  exact ⟨α, β, γ, N, T, hα, hβ, hαβ, hg, hT, hr, hsh⟩

/-- the same unified statement covers the rectangle (`gamma = pi/2`): the 3-4-5 rectangle through `exist_ii_printed` -/
theorem exist_ii_printed_rect34 : ∃ (N : ℕ) (T : PolyTiling N 4), T.P = rect34.P ∧ RegularPQ T.C ∧
    shape T.C = ({Real.arcsin (3 / 5), Real.pi / 2 - Real.arcsin (3 / 5), Real.pi / 2} : Multiset ℝ) := by
  have hα0 : 0 < Real.arcsin (3 / 5) := Real.arcsin_pos.mpr (by norm_num)
  have hα1 : Real.arcsin (3 / 5) < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr (by norm_num)
  have h35 : Real.sin (Real.arcsin (3 / 5)) = 3 / 5 := Real.sin_arcsin (by norm_num) (by norm_num)
  have hβs : Real.sin (Real.pi / 2 - Real.arcsin (3 / 5)) = 4 / 5 := by
    rw [Real.sin_pi_div_two_sub, Real.cos_arcsin]
    have : (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  refine exist_ii_printed rect34.P (α := Real.arcsin (3 / 5)) (β := Real.pi / 2 - Real.arcsin (3 / 5)) (γ := Real.pi / 2)
    hα0 (by linarith) (by positivity) (by ring) ⟨5, 3, by norm_num, by norm_num, by rw [h35, Real.sin_pi_div_two]; norm_num⟩
    ⟨5, 4, by norm_num, by norm_num, by rw [hβs, Real.sin_pi_div_two]; norm_num⟩ rect34_rational
    0 1 (by decide) (fun k hk0 hk1 => by rw [rect34_angle]) 1 1 ?_ ?_
  · rw [rect34_angle]; push_cast; ring
  · rw [rect34_angle]; push_cast; ring

/-- control: the 30-60-90 triangle violates the commensurability hypothesis (`sin (pi/3) = sqrt 3 / 2` is irrational against `sin (pi/2) = 1`) -/
theorem comm_fails_30_60_90 : ¬ Comm (Real.sin (Real.pi / 3)) (Real.sin (Real.pi / 2)) := by
  rintro ⟨p, q, hp, hq, h⟩
  rw [Real.sin_pi_div_three, Real.sin_pi_div_two] at h
  have hirr : Irrational (Real.sqrt 3) := Nat.prime_three.irrational_sqrt
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  apply hirr
  refine ⟨((2 * q / p : ℚ)), ?_⟩
  push_cast
  field_simp
  linarith

#print axioms Erdos634.Draft.Wk71.exist_ii_printed
#print axioms Erdos634.Draft.Wk71.exist_iii_printed
#print axioms Erdos634.Draft.Wk71.exist_ii_witness_378
#print axioms Erdos634.Draft.Wk71.exist_iii_witness_378
#print axioms Erdos634.Draft.Wk71.exist_ii_printed_rect34
#print axioms Erdos634.Draft.Wk71.comm_fails_30_60_90

end Erdos634.Draft.Wk71
