import Erdos634.Draft.Wk43A
import Erdos634.Draft.Wk43D1

/-!
# Wk43D2: a rational polygon with all angles `pi/3` or `2 pi/3` lives in the 60-degree lattice (DCG 48 (2012), Theorem 2.1 (viii) existence)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, p. 336: "Since A is rational and each angle of A equals pi/3 or 2pi/3, it follows that A
can be decomposed into congruent regular triangles"); skew-coordinate pattern of Wk36C1/Wk36B.

`lattice_struct`: for `P : ConvPoly M` rational with every angle `pi/3` or `2 pi/3` there are a frame `(u, w, eps)` (`Fr`, `w = Rot60 u`) and, for every vertex `j`,
integers `p_j, q_j` with `P.v j = V0 + p_j u + q_j w` (`V0 = P.v 0`), and for every edge `j` a positive integer `n_j` and a unit direction `(a_j, b_j) in D6` with
`P.v (j+1) - P.v j = n_j (a_j u + b_j w)`.
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.Wk36 Erdos634.Laczkovich9z3

namespace Erdos634.Draft.Wk43

theorem fin_succ_mk {M : ℕ} [NeZero M] (hM : 3 ≤ M) (k : ℕ) (hk : k < M) (hk' : k + 1 < M) :
    (⟨k, hk⟩ : Fin M) + 1 = ⟨k + 1, hk'⟩ := by
  apply Fin.ext
  rcases Erdos634.Draft.Wk35.val_succ hM ⟨k, hk⟩ with ⟨h, -⟩ | ⟨-, h⟩
  · exact h
  · simp at h; omega

theorem coords_of_eq {x y : Plane} (h : x = y) : x 0 = y 0 ∧ x 1 = y 1 := by subst h; exact ⟨rfl, rfl⟩

theorem lattice_struct {M : ℕ} [NeZero M] (P : ConvPoly M) (hr : RationalPoly P)
    (hang : ∀ i, P.angle i = Real.pi / 3 ∨ P.angle i = 2 * Real.pi / 3) :
    ∃ (u w : Plane) (ε : ℝ), Fr u w ε ∧ ∃ (n : Fin M → ℕ) (a b p q : Fin M → ℤ),
      (∀ j, 0 < n j) ∧ (∀ j, (a j, b j) ∈ D6) ∧ (∀ j, P.v j = pq (P.v 0) u w (p j) (q j)) ∧
      (∀ j, P.v (j + 1) - P.v j = (n j : ℝ) • ((a j : ℝ) • u + (b j : ℝ) • w)) := by
  have hM := P.three_le
  obtain ⟨ε, hε, hn⟩ := common_unit_all P hr
  choose n hnpos hside using hn
  have hnR : ∀ j, (0 : ℝ) < n j := fun j => by exact_mod_cast hnpos j
  obtain ⟨κ, hκdef⟩ : ∃ κ, κ = Real.sin (Real.pi / 3) := ⟨_, rfl⟩
  have hκ2 : κ ^ 2 = 3 / 4 := by rw [hκdef]; exact sin_third_sq
  have hκp : 0 < κ := by rw [hκdef]; exact sin_third_pos
  obtain ⟨u0, hu0⟩ : ∃ u0, u0 = E0 P 0 / n 0 := ⟨_, rfl⟩
  obtain ⟨u1, hu1⟩ : ∃ u1, u1 = E1 P 0 / n 0 := ⟨_, rfl⟩
  have hn0 : (n 0 : ℝ) ≠ 0 := (hnR 0).ne'
  have hE0 : E0 P 0 = n 0 * u0 := by rw [hu0]; field_simp
  have hE1 : E1 P 0 = n 0 * u1 := by rw [hu1]; field_simp
  have huu : u0 ^ 2 + u1 ^ 2 = ε ^ 2 := by
    have h := side_sq P 0
    rw [hside 0, hE0, hE1] at h
    apply mul_left_cancel₀ (pow_pos (hnR 0) 2).ne'
    linear_combination (-1 : ℝ) * h
  obtain ⟨u, hu0', hu1'⟩ : ∃ u : Plane, u 0 = u0 ∧ u 1 = u1 := ⟨mkPt u0 u1, mkPt_zero _ _, mkPt_one _ _⟩
  obtain ⟨w, hw0, hw1⟩ : ∃ w : Plane, w 0 = u0 / 2 - κ * u1 ∧ w 1 = κ * u0 + u1 / 2 :=
    ⟨mkPt (u0 / 2 - κ * u1) (κ * u0 + u1 / 2), mkPt_zero _ _, mkPt_one _ _⟩
  have F : Fr u w ε := by
    refine ⟨hε, ?_, ?_, ?_, ?_⟩
    · rw [hu0', hu1']; exact huu
    · rw [hw0, hw1]; linear_combination (1 / 4 + κ ^ 2) * huu + ε ^ 2 * hκ2
    · rw [hu0', hu1', hw0, hw1]; linear_combination (1 / 2) * huu
    · show 0 < u 0 * w 1 - u 1 * w 0
      rw [hu0', hu1', hw0, hw1]
      have : u0 * (κ * u0 + u1 / 2) - u1 * (u0 / 2 - κ * u1) = κ * ε ^ 2 := by linear_combination κ * huu
      rw [this]; positivity
  refine ⟨u, w, ε, F, ?_⟩
  have hvec : ∀ (j : Fin M) (a b : ℤ) (x : Plane), x 0 = n j * (a * u0 + b * (u0 / 2 - κ * u1)) →
      x 1 = n j * (a * u1 + b * (κ * u0 + u1 / 2)) → x = (n j : ℝ) • ((a : ℝ) • u + (b : ℝ) • w) := by
    intro j a b x h0 h1
    apply vec_eq
    · simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hu0', hw0]; exact h0
    · simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hu1', hw1]; exact h1
  have hcoord : ∀ (j : Fin M) (a b : ℤ) (x : Plane), x = (n j : ℝ) • ((a : ℝ) • u + (b : ℝ) • w) →
      x 0 = n j * (a * u0 + b * (u0 / 2 - κ * u1)) ∧ x 1 = n j * (a * u1 + b * (κ * u0 + u1 / 2)) := by
    intro j a b x h
    subst h
    constructor
    · simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hu0', hw0]
    · simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hu1', hw1]
  have key : ∀ k : ℕ, ∀ j : Fin M, j.val = k → ∃ a b p q : ℤ, (a, b) ∈ D6 ∧ P.v j = pq (P.v 0) u w p q ∧
      P.v (j + 1) - P.v j = (n j : ℝ) • ((a : ℝ) • u + (b : ℝ) • w) := by
    intro k
    induction k with
    | zero =>
      intro j hj
      have h0 : j = 0 := Fin.ext (by simpa using hj)
      subst h0
      refine ⟨1, 0, 0, 0, by decide, ?_, ?_⟩
      · simp [pq]
      · apply hvec
        · have : (P.v (0 + 1) - P.v 0) 0 = E0 P 0 := rfl
          rw [this, hE0]; push_cast; ring
        · have : (P.v (0 + 1) - P.v 0) 1 = E1 P 0 := rfl
          rw [this, hE1]; push_cast; ring
    | succ k ih =>
      intro j' hj'
      have hk0 : k < M := by have := j'.isLt; omega
      obtain ⟨j, hjk⟩ : ∃ j : Fin M, j.val = k := ⟨⟨k, hk0⟩, rfl⟩
      have hj1 : j + 1 = j' := by
        apply Fin.ext
        rcases Erdos634.Draft.Wk35.val_succ hM j with ⟨h, -⟩ | ⟨-, h⟩
        · omega
        · have := j'.isLt; omega
      obtain ⟨a, b, p, q, hD, hv, he⟩ := ih j hjk
      rw [hj1] at he
      obtain ⟨hc0, hc1⟩ := hcoord j a b _ he
      have hEj0 : E0 P j = n j * (a * u0 + b * (u0 / 2 - κ * u1)) := by
        have : E0 P j = (P.v j' - P.v j) 0 := by rw [← hj1]; rfl
        rw [this]; exact hc0
      have hEj1 : E1 P j = n j * (a * u1 + b * (κ * u0 + u1 / 2)) := by
        have : E1 P j = (P.v j' - P.v j) 1 := by rw [← hj1]; rfl
        rw [this]; exact hc1
      obtain ⟨c, hc, s0, s1⟩ := edge_step P j (by rw [hj1]; exact hang j')
      rw [hj1] at s0 s1
      rw [hside j, hside j', ← hκdef, hEj0, hEj1] at s0 s1
      have hpos : P.v j' = pq (P.v 0) u w (((p + (n j : ℤ) * a : ℤ)) : ℝ) (((q + (n j : ℤ) * b : ℤ)) : ℝ) := by
        calc P.v j' = P.v j + (P.v j' - P.v j) := by abel
          _ = _ := by
            rw [he, hv]
            unfold pq
            push_cast
            module
      rcases hc with rfl | rfl
      · obtain ⟨r0, r1⟩ := rot_dir_60 (a := (a : ℝ)) (b := (b : ℝ)) hκ2 hε (hnR j) s0 s1
        refine ⟨-b, a + b, p + (n j : ℤ) * a, q + (n j : ℤ) * b, by simpa using D6_rot60 _ hD, hpos, ?_⟩
        apply hvec
        · have : (P.v (j' + 1) - P.v j') 0 = E0 P j' := rfl
          rw [this, r0]; push_cast; ring
        · have : (P.v (j' + 1) - P.v j') 1 = E1 P j' := rfl
          rw [this, r1]; push_cast; ring
      · obtain ⟨r0, r1⟩ := rot_dir_120 (a := (a : ℝ)) (b := (b : ℝ)) hκ2 hε (hnR j) s0 s1
        refine ⟨-(a + b), a, p + (n j : ℤ) * a, q + (n j : ℤ) * b, by simpa using D6_rot120 _ hD, hpos, ?_⟩
        apply hvec
        · have : (P.v (j' + 1) - P.v j') 0 = E0 P j' := rfl
          rw [this, r0]; push_cast; ring
        · have : (P.v (j' + 1) - P.v j') 1 = E1 P j' := rfl
          rw [this, r1]; push_cast; ring
  choose a b p q hD hv he using fun j : Fin M => key j.val j rfl
  exact ⟨n, a, b, p, q, hnpos, hD, hv, he⟩

end Erdos634.Draft.Wk43

#print axioms Erdos634.Draft.Wk43.lattice_struct
