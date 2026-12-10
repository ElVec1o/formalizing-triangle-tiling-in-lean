import Mathlib
import Erdos634.Draft.Wk68K

/-!
# Wk68K2: Theorem 3.1 (iii): the polygon is a union of rational trapezoids (item 15b, atom R9, part 2)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich, DCG 48 (2012) 330-372, p. 334-335; DCG 19 (1998) 411-425, Lemma 8.  See `Wk68K` for the statement.
-/

namespace Erdos634.Draft.Wk68

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal.RG Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48
open Erdos634.Draft.Wk53

theorem ratSides_of_rational {M : ℕ} [NeZero M] (P : ConvPoly M) (hrat : RationalPoly P) :
    RatSides (P.side 0) (Erdos634.Draft.Wk45A.convLoop P).v := by
  intro j
  obtain ⟨p, q, hp, hq, h⟩ := hrat j 0
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  refine ⟨(q : ℚ) / p, ?_⟩
  have e : ‖(Erdos634.Draft.Wk45A.convLoop P).v (j + 1) - (Erdos634.Draft.Wk45A.convLoop P).v j‖ = P.side j := by
    show ‖P.v (j + 1) - P.v j‖ = dist (P.v j) (P.v (j + 1))
    rw [dist_comm, dist_eq_norm]
  rw [e]
  push_cast
  field_simp
  linarith

theorem cond3_trapDecR {M : ℕ} [NeZero M] (P : ConvPoly M) (hrat : RationalPoly P) {δ : ℝ} {rc : ℚ} (hcos : Real.cos δ = rc)
    (hne : δ ≠ Real.pi / 2) (i j : Fin M) (hij : i ≠ j) (hang : ∀ k, k ≠ i → k ≠ j → P.angle k = δ)
    (m n : ℕ) (hi : P.angle i = m * (Real.pi - δ)) (hj : P.angle j = n * (Real.pi - δ)) :
    ∃ u0 : ℝ, 0 < u0 ∧ ∃ k, TrapDecR u0 (Real.pi - δ) δ P.carrier k := by
  have h3 := P.three_le
  -- a vertex that is neither `i` nor `j`
  obtain ⟨k0, hk0i, hk0j⟩ : ∃ k0 : Fin M, k0 ≠ i ∧ k0 ≠ j := by
    by_contra hcon
    push Not at hcon
    have hsub : (Finset.univ : Finset (Fin M)) ⊆ {i, j} := by
      intro k _
      by_cases hki : k = i
      · simp [hki]
      · simp [hcon k hki]
    have := Finset.card_le_card hsub
    have h2 : ({i, j} : Finset (Fin M)).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  have hδb := polyAngle_bounds P k0
  rw [hang k0 hk0i hk0j] at hδb
  obtain ⟨hδ0, hδ1⟩ := hδb
  set ε : ℝ := Real.pi - δ with hεdef
  have hε : 0 < ε := by rw [hεdef]; linarith
  have hmpos : 0 < m := by
    have := (polyAngle_bounds P i).1
    rw [hi] at this
    by_contra hm0
    have : m = 0 := by omega
    subst this; simp at *
  have hnpos : 0 < n := by
    have := (polyAngle_bounds P j).1
    rw [hj] at this
    by_contra hn0
    have : n = 0 := by omega
    subst this; simp at *
  -- the angle sum
  have hsum := poly_angle_sum P
  have hk : ∀ k, P.angle k = δ + (if k = i then P.angle i - δ else 0) + (if k = j then P.angle j - δ else 0) := by
    intro k
    by_cases hki : k = i
    · subst hki
      have hkj : k ≠ j := hij
      simp [hkj]
    · by_cases hkj : k = j
      · subst hkj
        simp [hki]
      · simp [hki, hkj, hang k hki hkj]
  have hS : ∑ k, P.angle k = M * δ + (P.angle i - δ) + (P.angle j - δ) := by
    rw [Finset.sum_congr rfl (fun k _ => hk k)]
    simp [Finset.sum_add_distrib]
  have hM2 : (M : ℝ) - 2 = (m : ℝ) + n := by
    have hMc : ((M - 2 : ℕ) : ℝ) = (M : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    rw [hMc] at hsum
    rw [hS, hi, hj] at hsum
    have : ((M : ℝ) - 2 - ((m : ℝ) + n)) * ε = 0 := by rw [hεdef]; nlinarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have hMn : M = m + n + 2 := by
    have : (M : ℝ) = (m : ℝ) + n + 2 := by linarith
    exact_mod_cast this
  -- the labelled polygon
  let A : PolyG ε δ :=
    { N := M
      inst := inferInstance
      P := Erdos634.Draft.Wk45A.convLoop P
      ccw := Erdos634.Draft.Wk45A.shoe_pos P
      p := fun k => if k = i ∨ k = j then 0 else 1
      r := fun k => (if k = i then m else 0) + (if k = j then n else 0)
      ang := fun k => by
        rw [conv_intAngle]
        by_cases hki : k = i
        · subst hki
          have hkj : k ≠ j := hij
          simp [hkj, hi]
        · by_cases hkj : k = j
          · subst hkj
            simp [hki, hj]
          · simp [hki, hkj, hang k hki hkj]
      pne := fun k => by
        by_cases hki : k = i
        · subst hki
          have hkj : k ≠ j := hij
          simp [hkj]; omega
        · by_cases hkj : k = j
          · subst hkj
            simp [hki]; omega
          · simp [hki, hkj]
      bal := by
        have hp : ∑ k : Fin M, (if k = i ∨ k = j then 0 else 1) + 2 = M := by
          have h1 : ∀ k : Fin M, (if k = i ∨ k = j then 0 else 1) + ((if k = i then 1 else 0) + (if k = j then 1 else 0)) = 1 := by
            intro k
            by_cases hki : k = i
            · subst hki; have : k ≠ j := hij; simp [this]
            · by_cases hkj : k = j
              · subst hkj; simp [hki]
              · simp [hki, hkj]
          have h2 : ∑ k : Fin M, ((if k = i ∨ k = j then 0 else 1) + ((if k = i then 1 else 0) + (if k = j then 1 else 0))) = ∑ _k : Fin M, (1 : ℕ) :=
            Finset.sum_congr rfl (fun k _ => h1 k)
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h2
          simp at h2
          omega
        have hr : ∑ k : Fin M, ((if k = i then m else 0) + (if k = j then n else 0)) = m + n := by
          rw [Finset.sum_add_distrib]; simp
        show ∑ k : Fin M, (if k = i ∨ k = j then 0 else 1) = ∑ k : Fin M, ((if k = i then m else 0) + (if k = j then n else 0))
        rw [hr]; omega }
  have hrA : RatSides (P.side 0) A.P.v := ratSides_of_rational P hrat
  have hu0 : 0 < P.side 0 := Erdos634.Laczkovich9z3.side_pos P 0
  have hεne : ε ≠ Real.pi / 2 := by
    intro h; apply hne; rw [hεdef] at h; linarith
  obtain ⟨k, hk'⟩ := lemma8R hε hδ0 (by rw [hεdef]; ring) hεne hu0 hcos A hrA
  refine ⟨P.side 0, hu0, k, ?_⟩
  have : loopRegion A.P = P.carrier := Erdos634.Draft.Wk45B.loopRegion_convLoop P
  rw [← this]; exact hk'

end Erdos634.Draft.Wk68
