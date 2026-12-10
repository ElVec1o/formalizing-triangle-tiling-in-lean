import Mathlib
import Erdos634.Draft.Wk70A
import Erdos634.Draft.LaczFormal9y

/-!
# Wk70B: Theorem 2.1 existence (ii), (iii), `gamma = pi/2`, as printed (regular tiling, exact angles), with witnesses (item 15d, atom R11c)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, p. 334-335: existence (i), (ii), (iii)); framework Beeson, Beeson-Zhang.

`exist_ii_halfpi`, `exist_iii_halfpi`: `alpha, beta, gamma > 0`, `alpha + beta + gamma = pi`, `gamma = pi/2`, `sin alpha`, `sin beta` commensurable with `sin gamma`, `P : ConvPoly M` rational with the angle data of (ii) resp. (iii):
there is a `PolyTiling N M` of `P` by congruent triangles, REGULAR (`RegularPQ`, the model's vertices 0, 1 carry `alpha, beta`), with shape exactly `{alpha, beta, gamma}`.
(Both angle clauses force `A` to be a rectangle: `Wk69.cond3_halfpi_isPara`.)  Witness: the `3 x 4` rectangle `rect34` with the 3-4-5 angles.  Negative control: `halfpi_needs_rational` (a polygon that is not
rational, i.e. incommensurable sides, has no `p, q` from `rat_pq`: `Comm` fails for `1` and `0`).
-/

namespace Erdos634.Draft.Wk70

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.Laczkovich9z6 Erdos634.Draft.LaczFormal.RG
  Erdos634.Draft.Wk69

/-- common core: a rational polygon with all angles right (given as `IsPara` plus all angles `pi/2`) is regularly tiled with the shape `{alpha, beta, pi/2}` -/
theorem halfpi_core {M : ℕ} [NeZero M] (P : ConvPoly M) (hpara : IsPara P) (hall : ∀ k, P.angle k = Real.pi / 2) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hs : α + β = Real.pi / 2) (h1 : Comm (Real.sin α) 1) (h2 : Comm (Real.sin β) 1) (hrat : RationalPoly P) :
    ∃ (N : ℕ) (T : PolyTiling N M), T.P = P ∧ RegularPQ T.C ∧ shape T.C = ({α, β, Real.pi / 2} : Multiset ℝ) := by
  obtain ⟨hM, hpg⟩ := hpara
  subst hM
  have sα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  have sβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ (by linarith [Real.pi_pos])
  have d1 : 0 < P.side 0 := Erdos634.Laczkovich9z3.side_pos P 0
  have d2 : 0 < P.side 1 := Erdos634.Laczkovich9z3.side_pos P 1
  obtain ⟨p, q, hp, hq, hpq⟩ := rat_pq d1 d2 sα sβ (hrat 0 1) h1 h2
  exact rect_core P (hpg 0) (hall 0) hα hβ hs p q hp hq hpq

/-- **Theorem 2.1 existence (ii), `gamma = pi/2`:** a regular tiling by congruent triangles of exactly the angles `alpha, beta, gamma`. -/
theorem exist_ii_halfpi {M : ℕ} [NeZero M] (P : ConvPoly M) {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hs : α + β + γ = Real.pi)
    (h1 : Comm (Real.sin α) (Real.sin γ)) (h2 : Comm (Real.sin β) (Real.sin γ)) (hγ2 : γ = Real.pi / 2)
    (hrat : RationalPoly P) (i j : Fin M) (hij : i ≠ j) (hang : ∀ k, k ≠ i → k ≠ j → P.angle k = γ) (m n : ℕ)
    (hi : P.angle i = m * (α + β)) (hj : P.angle j = n * (α + β)) :
    ∃ (N : ℕ) (T : PolyTiling N M), T.P = P ∧ RegularPQ T.C ∧ shape T.C = ({α, β, γ} : Multiset ℝ) := by
  subst hγ2
  have hab : α + β = Real.pi - Real.pi / 2 := by linarith
  rw [hab] at hi hj
  obtain ⟨hpara, hall⟩ := rect_data P i j hij hang m n hi hj
  rw [Real.sin_pi_div_two] at h1 h2
  exact halfpi_core P hpara hall hα hβ (by linarith) h1 h2 hrat

/-- **Theorem 2.1 existence (iii), `gamma = pi/2`.** -/
theorem exist_iii_halfpi {M : ℕ} [NeZero M] (P : ConvPoly M) {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hs : α + β + γ = Real.pi)
    (h1 : Comm (Real.sin α) (Real.sin γ)) (h2 : Comm (Real.sin β) (Real.sin γ)) (hγ2 : γ = Real.pi / 2)
    (hrat : RationalPoly P) (i j : Fin M) (hij : i ≠ j) (hang : ∀ k, k ≠ i → k ≠ j → P.angle k = α + β) (m n : ℕ)
    (hi : P.angle i = m * γ) (hj : P.angle j = n * γ) :
    ∃ (N : ℕ) (T : PolyTiling N M), T.P = P ∧ RegularPQ T.C ∧ shape T.C = ({α, β, γ} : Multiset ℝ) := by
  subst hγ2
  have hab : α + β = Real.pi / 2 := by linarith
  have hang' : ∀ k, k ≠ i → k ≠ j → P.angle k = Real.pi / 2 := fun k hki hkj => by rw [hang k hki hkj, hab]
  have hi' : P.angle i = m * (Real.pi - Real.pi / 2) := by rw [hi]; ring
  have hj' : P.angle j = n * (Real.pi - Real.pi / 2) := by rw [hj]; ring
  obtain ⟨hpara, hall⟩ := rect_data P i j hij hang' m n hi' hj'
  rw [Real.sin_pi_div_two] at h1 h2
  exact halfpi_core P hpara hall hα hβ hab h1 h2 hrat

/-! ### witnesses and a control -/

/-- witness: the `3 x 4` rectangle with the angles `arcsin (3/5)`, `pi/2 - arcsin (3/5)`, `pi/2`: every hypothesis of `exist_ii_halfpi` and of `exist_iii_halfpi` holds -/
theorem halfpi_witness_data : ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ α + β + γ = Real.pi ∧ Comm (Real.sin α) (Real.sin γ) ∧ Comm (Real.sin β) (Real.sin γ) ∧ γ = Real.pi / 2 := by
  have h35 : Real.sin (Real.arcsin (3 / 5)) = 3 / 5 := Real.sin_arcsin (by norm_num) (by norm_num)
  have hα0 : 0 < Real.arcsin (3 / 5) := Real.arcsin_pos.mpr (by norm_num)
  have hα1 : Real.arcsin (3 / 5) < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr (by norm_num)
  have hβs : Real.sin (Real.pi / 2 - Real.arcsin (3 / 5)) = 4 / 5 := by
    rw [Real.sin_pi_div_two_sub, Real.cos_arcsin]
    have : (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  exact ⟨Real.arcsin (3 / 5), Real.pi / 2 - Real.arcsin (3 / 5), Real.pi / 2, hα0, by linarith, by ring,
    ⟨5, 3, by norm_num, by norm_num, by rw [h35, Real.sin_pi_div_two]; norm_num⟩,
    ⟨5, 4, by norm_num, by norm_num, by rw [hβs, Real.sin_pi_div_two]; norm_num⟩, rfl⟩

theorem exist_ii_halfpi_witness : ∃ (N : ℕ) (T : PolyTiling N 4), T.P = Erdos634.Laczkovich9y.rect34.P ∧ RegularPQ T.C ∧
    shape T.C = ({Real.arcsin (3 / 5), Real.pi / 2 - Real.arcsin (3 / 5), Real.pi / 2} : Multiset ℝ) := by
  have hα0 : 0 < Real.arcsin (3 / 5) := Real.arcsin_pos.mpr (by norm_num)
  have hα1 : Real.arcsin (3 / 5) < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr (by norm_num)
  have h35 : Real.sin (Real.arcsin (3 / 5)) = 3 / 5 := Real.sin_arcsin (by norm_num) (by norm_num)
  have hβs : Real.sin (Real.pi / 2 - Real.arcsin (3 / 5)) = 4 / 5 := by
    rw [Real.sin_pi_div_two_sub, Real.cos_arcsin]
    have : (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  refine exist_ii_halfpi Erdos634.Laczkovich9y.rect34.P (α := Real.arcsin (3 / 5)) (β := Real.pi / 2 - Real.arcsin (3 / 5)) (γ := Real.pi / 2)
    hα0 (by linarith) (by ring) ⟨5, 3, by norm_num, by norm_num, by rw [h35, Real.sin_pi_div_two]; norm_num⟩
    ⟨5, 4, by norm_num, by norm_num, by rw [hβs, Real.sin_pi_div_two]; norm_num⟩ rfl Erdos634.Laczkovich9y.rect34_rational
    0 1 (by decide) (fun k hk0 hk1 => by rw [Erdos634.Laczkovich9y.rect34_angle]) 1 1 ?_ ?_
  · rw [Erdos634.Laczkovich9y.rect34_angle]; push_cast; ring
  · rw [Erdos634.Laczkovich9y.rect34_angle]; push_cast; ring

theorem exist_iii_halfpi_witness : ∃ (N : ℕ) (T : PolyTiling N 4), T.P = Erdos634.Laczkovich9y.rect34.P ∧ RegularPQ T.C ∧
    shape T.C = ({Real.arcsin (3 / 5), Real.pi / 2 - Real.arcsin (3 / 5), Real.pi / 2} : Multiset ℝ) := by
  have hα0 : 0 < Real.arcsin (3 / 5) := Real.arcsin_pos.mpr (by norm_num)
  have hα1 : Real.arcsin (3 / 5) < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr (by norm_num)
  have h35 : Real.sin (Real.arcsin (3 / 5)) = 3 / 5 := Real.sin_arcsin (by norm_num) (by norm_num)
  have hβs : Real.sin (Real.pi / 2 - Real.arcsin (3 / 5)) = 4 / 5 := by
    rw [Real.sin_pi_div_two_sub, Real.cos_arcsin]
    have : (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  refine exist_iii_halfpi Erdos634.Laczkovich9y.rect34.P (α := Real.arcsin (3 / 5)) (β := Real.pi / 2 - Real.arcsin (3 / 5)) (γ := Real.pi / 2)
    hα0 (by linarith) (by ring) ⟨5, 3, by norm_num, by norm_num, by rw [h35, Real.sin_pi_div_two]; norm_num⟩
    ⟨5, 4, by norm_num, by norm_num, by rw [hβs, Real.sin_pi_div_two]; norm_num⟩ rfl Erdos634.Laczkovich9y.rect34_rational
    0 1 (by decide) (fun k hk0 hk1 => by rw [Erdos634.Laczkovich9y.rect34_angle]; ring) 1 1 ?_ ?_
  · rw [Erdos634.Laczkovich9y.rect34_angle]; push_cast; ring
  · rw [Erdos634.Laczkovich9y.rect34_angle]; push_cast; ring

/-- negative control: the arithmetic of `rat_pq` needs the sides commensurable; `Comm` of a positive number with `0` fails, so e.g. a degenerate side `0` is excluded -/
theorem halfpi_needs_rational (x : ℝ) (hx : x ≠ 0) : ¬ Comm x 0 := comm_zero_fails x hx

#print axioms Erdos634.Draft.Wk70.rect_core
#print axioms Erdos634.Draft.Wk70.exist_ii_halfpi
#print axioms Erdos634.Draft.Wk70.exist_iii_halfpi
#print axioms Erdos634.Draft.Wk70.exist_ii_halfpi_witness
#print axioms Erdos634.Draft.Wk70.exist_iii_halfpi_witness

end Erdos634.Draft.Wk70
