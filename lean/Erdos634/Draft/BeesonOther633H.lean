import Mathlib
import Erdos634.Draft.BeesonOther633G
import Erdos634.Draft.BeesonOther633D

/-!
# Beeson-Laczkovich-Zhang, "Solution of Erdos Problem 633" (arXiv 2604.03609 v3): Theorem 1, forward direction, assembled (conditional)

SUPERSEDED (2026-10-26, audit gap G8): the hypotheses `hThm4`, `hThm8`, `hrat` named below are discharged in `B633NI`/`B633EG` (`thm1_iff_unc`, `thm3_unc`); statements kept unchanged.

NOTE, UNAUDITED.  Credit: Beeson, Laczkovich, Zhang (2604.03609: statements and printed proofs), Laczkovich (2012, Thm 6 = reptile counts; 1995, Thm 4.1 / 5.3),
Beeson (arXiv 1206.2229, Thm 4: `N + m^2 = 2k^2`, a HYPOTHESIS here, user caution: that paper may be partly retracted), Beeson-Zhang (Thm 8), Beeson-Rosu, Paliy, Herdt.
Formalization debt, not progress on the /goal outcomes.

* `Thm6Out N L` is the printed Thm 6 conclusion (reptile with N tiles: N = M^2, or N = M^2 + K^2 with T right with legs ratio M/K, or N = 3 M^2 with T the 30-60-90).
  `reptile_forward`: from it and `N` not a square: (2) or (3) of Thm 1.  PROVED (given `Thm6Out`).
* `nonreptile_full`: the non-reptile case, with Thm 5 (`hrat`), Thm 8 (`hThm8`), and Beeson's Thm 4 (`hThm4`, gives `N = 2k^2 - m^2` for the tile with 3 alpha + 2 beta = pi),
  concluding (4), (5), (6), (7) INCLUDING the clause "2K^2 - M^2 is not a square", or (8).
* `thm1_forward`: all together: `ThmOneRHS T`, hypotheses `hrat`, `hThm8`, `hThm4`, `hThm6` (Thm 6 only for reptilings).
* `clause7_transfer`: the Prop 29 (2) arithmetic for ARBITRARY integer (M, K) with M/K = m/k (the scaling step), integer version.

WHICH FORWARD DIRECTIONS ARE PROVED:  (1) unconditionally (two equal angles; `iso_perm`).  (2), (3): conditional on Thm 6 only.  (4), (5), (6), (8): conditional on Thm 5 and Thm 8
(Laczkovich 4.1 is a proved Lean theorem, Props 9, 10 proved).  (7): conditional on Thm 5, Thm 8 and Beeson Thm 4.  Hypotheses satisfied on the project data: for the 143 dissection (`thm11_witness`)
`hrat` holds (antecedent false), `hThm4` and `hThm6` hold vacuously (tile (3,5,7) has 3a+2b != pi; not a reptiling); `hThm8` is NOT discharged for 143 in Lean.
-/

open Real Erdos634.Geometry Erdos634.Draft.BeesonOther633A Erdos634.Draft.BeesonOther633B Erdos634.Draft.BeesonOther633C Erdos634.Draft.BeesonOther633F Erdos634.Draft.BeesonOther633G

namespace Erdos634.Draft.BeesonOther633H

/-! ### Thm 6 (reptile counts) and cases (2), (3) -/

/-- `L` (the angle list of `T`) is a right triangle whose legs are in ratio `M/K` (some acute angle `A` has `tan A = M/K`), `M, K > 0`. -/
def IsRightLegs (L : List ℝ) (M K : ℕ) : Prop :=
  0 < M ∧ 0 < K ∧ ∃ A B : ℝ, [A, B, π / 2].Perm L ∧ tan A = (M : ℝ) / K

/-- The printed conclusion of Laczkovich's Thm 6 (as quoted in the paper), for the angle list `L` of `T` and the tile count `N` of a reptiling. -/
def Thm6Out (N : ℕ) (L : List ℝ) : Prop :=
  IsSquare N ∨ (∃ M K : ℕ, N = M ^ 2 + K ^ 2 ∧ IsRightLegs L M K) ∨ (∃ M : ℕ, N = 3 * M ^ 2 ∧ [π / 6, π / 2, π / 3].Perm L)

theorem reptile_forward {N : ℕ} {L : List ℝ} (h6 : Thm6Out N L) (hN : ¬ IsSquare N) :
    ∃ A B C : ℝ, [A, B, C].Perm L ∧ (C2 A B C ∨ C3 A B C) := by
  rcases h6 with h | ⟨M, K, hNMK, hM, hK, A, B, hp, ht⟩ | ⟨M, _, hp⟩
  · exact absurd h hN
  · refine ⟨A, B, π / 2, hp, Or.inl ⟨rfl, M, K, hM, hK, ht, ?_⟩⟩
    rw [hNMK] at hN
    exact hN
  · exact ⟨π / 6, π / 2, π / 3, hp, Or.inr ⟨rfl, rfl, rfl⟩⟩

/-- Controls for Thm 6 consequences.  Right triangle with legs 1, 2: N = 5 = 1^2 + 2^2 is an allowed reptile count, and it gives case (2). -/
theorem thm6_ctl_legs12 (A : ℝ) (hA : tan A = 1 / 2) : Thm6Out 5 [A, π / 2 - A, π / 2] ∧
    ∃ A' B' C' : ℝ, [A', B', C'].Perm [A, π / 2 - A, π / 2] ∧ (C2 A' B' C' ∨ C3 A' B' C') := by
  have h6 : Thm6Out 5 [A, π / 2 - A, π / 2] :=
    Or.inr (Or.inl ⟨1, 2, by norm_num, by norm_num, by norm_num, A, π / 2 - A, List.Perm.refl _, by rw [hA]; norm_num⟩)
  refine ⟨h6, reptile_forward h6 ?_⟩
  rintro ⟨w, hw⟩
  have : w ≤ 2 := by nlinarith
  interval_cases w <;> omega

/-- 30-60-90: N = 3 (= 3 * 1^2) allowed, gives case (3). -/
theorem thm6_ctl_30_60_90 : Thm6Out 3 [π / 6, π / 2, π / 3] ∧
    ∃ A B C : ℝ, [A, B, C].Perm [π / 6, π / 2, π / 3] ∧ (C2 A B C ∨ C3 A B C) := by
  have h6 : Thm6Out 3 [π / 6, π / 2, π / 3] := Or.inr (Or.inr ⟨1, by norm_num, List.Perm.refl _⟩)
  refine ⟨h6, reptile_forward h6 ?_⟩
  rintro ⟨w, hw⟩
  have : w ≤ 2 := by nlinarith
  interval_cases w <;> omega

/-- Negative control: the 3-4-5 triangle (legs 3, 4): N = 3^2 + 4^2 = 25 is a square, so the hypothesis `¬ IsSquare N` of `reptile_forward` fails (case (2) needs `M^2 + K^2` non-square). -/
theorem thm6_ctl_345_square : IsSquare (3 ^ 2 + 4 ^ 2 : ℕ) := ⟨5, by norm_num⟩

/-- Equilateral: any reptile count is a square N = M^2 (here 4) -- covered by the first alternative. -/
theorem thm6_ctl_equilateral : Thm6Out 4 [π / 3, π / 3, π / 3] := Or.inl ⟨2, by norm_num⟩

/-! ### Clause of (7): `2K^2 - M^2` is not a square -/

/-- Prop 29 (2) scaling step, integer version: `N + m^2 = 2 k^2`, `M k = m K`, `K != 0`, `k != 0`; if `2K^2 - M^2` is a square, so is `N`. -/
theorem clause7_transfer {N : ℕ} {M K m k : ℤ} (hK : K ≠ 0) (hMk : M * k = m * K)
    (hN : (N : ℤ) + m ^ 2 = 2 * k ^ 2) (hsq : IsSquare (2 * K ^ 2 - M ^ 2)) : IsSquare N := by
  obtain ⟨y, hy⟩ := hsq
  have h1 : K ^ 2 * N = (k * y) ^ 2 := by
    have : k ^ 2 * (2 * K ^ 2 - M ^ 2) = K ^ 2 * N := by
      have : (M * k) ^ 2 = (m * K) ^ 2 := by rw [hMk]
      nlinarith [this, hN]
    calc K ^ 2 * (N : ℤ) = k ^ 2 * (2 * K ^ 2 - M ^ 2) := this.symm
      _ = (k * y) ^ 2 := by rw [hy]; ring
  have hd : K ^ 2 ∣ (k * y) ^ 2 := ⟨N, by rw [← h1]⟩
  obtain ⟨z, hz⟩ := (Int.pow_dvd_pow_iff (by norm_num : (2 : ℕ) ≠ 0)).mp hd
  have hK2 : K ^ 2 ≠ 0 := pow_ne_zero 2 hK
  have h2 : (N : ℤ) = z ^ 2 := by
    apply mul_left_cancel₀ hK2
    rw [h1, hz]; ring
  refine ⟨z.natAbs, ?_⟩
  have : ((z.natAbs * z.natAbs : ℕ) : ℤ) = N := by
    push_cast; rw [abs_mul_abs_self, h2]; ring
  exact_mod_cast this.symm

/-- Control: the tile (2,3,4) tilings: `(m,k) = (3,6)` with `N = 63`, and `(M,K) = (1,2)` (same ratio): `2K^2 - M^2 = 7` is not a square, matching `63` not a square. -/
theorem clause7_ctl63 : ¬ IsSquare ((2 : ℤ) * 2 ^ 2 - 1 ^ 2) := by
  intro h
  have hN : IsSquare (63 : ℕ) := clause7_transfer (N := 63) (M := 1) (K := 2) (m := 3) (k := 6) (by norm_num) (by norm_num) (by norm_num) h
  obtain ⟨w, hw⟩ := hN
  have : w ≤ 8 := by nlinarith
  interval_cases w <;> omega

theorem clause7_ctl28 : ¬ IsSquare ((2 : ℤ) * 2 ^ 2 - 1 ^ 2) := by
  intro h
  have hN : IsSquare (28 : ℕ) := clause7_transfer (N := 28) (M := 1) (K := 2) (m := 2) (k := 4) (by norm_num) (by norm_num) (by norm_num) h
  obtain ⟨w, hw⟩ := hN
  have : w ≤ 6 := by nlinarith
  interval_cases w <;> omega

/-- Control, the printed triquadratic `(5,25,1225)`: `N = 35^2`, `(M,K) = (1,5)`: `2K^2 - M^2 = 49 = 7^2` IS a square, consistent with `N` a square (Prop 29 (2), both directions agree). -/
theorem clause7_ctl1225 : IsSquare ((2 : ℤ) * 5 ^ 2 - 1 ^ 2) ∧ IsSquare (1225 : ℕ) := ⟨⟨7, by norm_num⟩, ⟨35, by norm_num⟩⟩

/-! ### Isosceles: case (1) -/

theorem iso_aux (a b c : ℝ) (h : a = b ∨ a = c ∨ b = c) :
    ∃ A B C : ℝ, [A, B, C].Perm [a, b, c] ∧ C1 A B C := by
  rcases h with h | h | h
  · exact ⟨a, b, c, List.Perm.refl _, h⟩
  · exact ⟨a, c, b, List.Perm.cons a (List.Perm.swap _ _ _), h⟩
  · exact ⟨b, c, a, (List.Perm.cons b (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _), h⟩

/-- Case (1): two equal angles. -/
theorem iso_perm (T : Tri) {i j : Fin 3} (h : i ≠ j) (he : T.angleAt i = T.angleAt j) :
    ∃ A B C : ℝ, [A, B, C].Perm [T.angleAt 0, T.angleAt 1, T.angleAt 2] ∧ C1 A B C := by
  apply iso_aux
  fin_cases i <;> fin_cases j <;> simp at h he ⊢ <;> first | exact Or.inl he | exact Or.inl he.symm | exact Or.inr (Or.inl he) | exact Or.inr (Or.inl he.symm) | exact Or.inr (Or.inr he) | exact Or.inr (Or.inr he.symm)

/-! ### Non-reptile case with the clause of (7) -/

theorem nonreptile_full {N : ℕ} (D : Erdos634.Draft.LaczFormal.RG.SimRD N) (T : Tri) (hreg : D.region = T.carrier)
    (hN : ¬ IsSquare N)
    (hniso : ∀ i j, i ≠ j → T.angleAt i ≠ T.angleAt j)
    (hrat : (∀ l, ∃ q : ℚ, D.model.angleAt l = q * π) →
      [T.angleAt 0, T.angleAt 1, T.angleAt 2].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2])
    (hThm8 : ∀ α β : ℝ, [α, β, π - α - β].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] → Comm α β)
    (hThm4 : ∀ α β : ℝ, 3 * α + 2 * β = π → [α, β, π - α - β].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] →
      [T.angleAt 0, T.angleAt 1, T.angleAt 2].Perm [2 * α, β, α + β] →
      ∃ m k : ℤ, k ≠ 0 ∧ 2 * sin (α / 2) = (m : ℝ) / k ∧ (N : ℤ) + m ^ 2 = 2 * k ^ 2)
    (hnr : ¬ [T.angleAt 0, T.angleAt 1, T.angleAt 2].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2]) :
    ∃ A B C : ℝ, [A, B, C].Perm [T.angleAt 0, T.angleAt 1, T.angleAt 2] ∧
      (C4 A B C ∨ C5 A B C ∨ C6 A B C ∨ C7 A B C ∨ C8 A B C) := by
  rcases thm11 D T hreg hniso hrat with h | ⟨α, β, hirr, hinc, sh, hp⟩
  · exact absurd h hnr
  have mem : ∀ x ∈ [α, β, π - α - β], 0 < x := by
    intro x hx
    have := hp.subset hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h | h <;> rw [h] <;> exact Erdos634.MarchFlank.cornerAngle_pos D.model _
  have hα : 0 < α := mem α (by simp)
  have hβ : 0 < β := mem β (by simp)
  have hγ : 0 < π - α - β := mem _ (by simp)
  have hComm := hThm8 α β hp
  rcases sh with ⟨hrel, h | h⟩ | ⟨hrel, h | h | h | h⟩
  · obtain ⟨⟨q1, h1⟩, ⟨q2, h2⟩⟩ := hComm
    have hsγ : 0 < sin (π - α - β) := Real.sin_pos_of_pos_of_lt_pi hγ (by linarith)
    have hsa : (q1 : ℝ) * sin (π - α - β) = 1 * sin α := by rw [h1]; field_simp
    have hsb : (q2 : ℝ) * sin (π - α - β) = 1 * sin β := by rw [h2]; field_simp
    obtain ⟨s, hs⟩ := (prop9 hα hβ one_pos hrel hsa hsb).mp ⟨⟨q1, by simp⟩, ⟨q2, by simp⟩⟩
    exact ⟨α, 2 * α, 2 * β, h.symm, Or.inr (Or.inr (Or.inl ⟨rfl, s, hs.symm⟩))⟩
  · obtain ⟨m, k, hk, hmk, hN4⟩ := hThm4 α β hrel hp h
    refine ⟨2 * α, β, α + β, h.symm, Or.inr (Or.inr (Or.inr (Or.inl ⟨by ring, m, k, hk, ?_, ?_⟩)))⟩
    · rw [show 2 * α / 4 = α / 2 by ring]; exact hmk
    · rintro ⟨r, hr⟩
      apply hN
      have h2 : ((r.natAbs * r.natAbs : ℕ) : ℤ) = N := by
        push_cast; rw [abs_mul_abs_self]; linarith
      exact ⟨r.natAbs, by exact_mod_cast h2.symm⟩
  all_goals
    have hs3 : α + β = π / 3 := by linarith
    have c1 := (prop10_comm_iff (Or.inl hs3)).mp hComm
    have c2 := (prop10_cond_iff hα (by linarith)).mp c1
  · exact ⟨α, 2 * α, 3 * β, h.symm, Or.inr (Or.inl ⟨rfl, c2⟩)⟩
  · exact ⟨α, 2 * β, 2 * α + β, h.symm, Or.inr (Or.inr (Or.inr (Or.inr ⟨by ring, c2⟩)))⟩
  · exact ⟨α, α + 2 * β, α + β,
      ((List.Perm.cons α (List.Perm.swap (α + β) (α + 2 * β) [])).trans h.symm),
      Or.inl ⟨hs3, c2⟩⟩
  · obtain ⟨⟨p, hpp⟩, ⟨q, hqq⟩⟩ := c1
    refine ⟨2 * α, 2 * β, α + β, h.symm, Or.inl ⟨hs3, p / q, ?_⟩⟩
    rw [show 2 * α / 2 = α by ring, Real.tan_eq_sin_div_cos]
    push_cast
    rw [hpp, hqq, mul_div_assoc]

/-! ### Assembly -/

/-- **Theorem 1, left to right, for a dissection of `T` into `N` (non-square) similar tiles.**  Hypotheses (cited, NOT proved here): `hrat` = Thm 5 (Laczkovich 5.3),
`hThm8` = Beeson-Zhang Thm 1.2, `hThm4` = Beeson 1206.2229 Thm 4 (`N = 2k^2 - m^2`, `2 sin (alpha/2) = m/k`), `hThm6` = Laczkovich's Thm 6 (for reptilings). -/
theorem thm1_forward {N : ℕ} (D : Erdos634.Draft.LaczFormal.RG.SimRD N) (T : Tri) (hreg : D.region = T.carrier)
    (hN : ¬ IsSquare N)
    (hrat : (∀ l, ∃ q : ℚ, D.model.angleAt l = q * π) →
      [T.angleAt 0, T.angleAt 1, T.angleAt 2].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2])
    (hThm8 : ∀ α β : ℝ, [α, β, π - α - β].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] → Comm α β)
    (hThm4 : ∀ α β : ℝ, 3 * α + 2 * β = π → [α, β, π - α - β].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] →
      [T.angleAt 0, T.angleAt 1, T.angleAt 2].Perm [2 * α, β, α + β] →
      ∃ m k : ℤ, k ≠ 0 ∧ 2 * sin (α / 2) = (m : ℝ) / k ∧ (N : ℤ) + m ^ 2 = 2 * k ^ 2)
    (hThm6 : [T.angleAt 0, T.angleAt 1, T.angleAt 2].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] →
      Thm6Out N [T.angleAt 0, T.angleAt 1, T.angleAt 2]) :
    ThmOneRHS T := by
  by_cases hniso : ∀ i j, i ≠ j → T.angleAt i ≠ T.angleAt j
  · by_cases hrep : [T.angleAt 0, T.angleAt 1, T.angleAt 2].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2]
    · obtain ⟨A, B, C, hp, h⟩ := reptile_forward (hThm6 hrep) hN
      exact ⟨A, B, C, hp, by rcases h with h | h; exacts [Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h))]⟩
    · obtain ⟨A, B, C, hp, h⟩ := nonreptile_full D T hreg hN hniso hrat hThm8 hThm4 hrep
      exact ⟨A, B, C, hp, by
        rcases h with h | h | h | h | h
        exacts [Or.inr (Or.inr (Or.inr (Or.inl h))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))),
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))]⟩
  · push Not at hniso
    obtain ⟨i, j, hij, he⟩ := hniso
    obtain ⟨A, B, C, hp, h⟩ := iso_perm T hij he
    exact ⟨A, B, C, hp, Or.inl h⟩

/-! ### Controls on the project data (angle level) -/

/-- Angle-list form of `ThmOneRHS`. -/
def RHSL (L : List ℝ) : Prop :=
  ∃ A B C : ℝ, [A, B, C].Perm L ∧ (C1 A B C ∨ C2 A B C ∨ C3 A B C ∨ C4 A B C ∨ C5 A B C ∨ C6 A B C ∨ C7 A B C ∨ C8 A B C)

theorem rhs_iff (T : Tri) : ThmOneRHS T ↔ RHSL [T.angleAt 0, T.angleAt 1, T.angleAt 2] := Iff.rfl

/-- 99 and 44 (targets `(b,b,3a)`): isosceles, case (1). -/
theorem ctl_99_44_iso (a b : ℝ) : RHSL [b, b, 3 * a] := ⟨b, b, 3 * a, List.Perm.refl _, Or.inl rfl⟩

/-- 143: target `(2a, 2b, a+b)`, `a = arccos (13/14)`, case (4). -/
theorem ctl_143_rhs : ∃ a b : ℝ, a = arccos (13 / 14) ∧ RHSL [2 * a, 2 * b, a + b] := by
  obtain ⟨a, b, h, _, hc⟩ := ctl_143_C4
  exact ⟨a, b, h, 2 * a, 2 * b, a + b, List.Perm.refl _, Or.inr (Or.inr (Or.inr (Or.inl hc)))⟩

/-- 28 and 63: target `(2a, b, a+b)`, tile (2,3,4), `sin (a/2) = 1/4`: case (7) including the clause; with the tile counts `N = 28, 63` nonsquare (`clause7_ctl28`, `clause7_ctl63`). -/
theorem ctl_28_63_rhs (a b : ℝ) (hrel : 3 * a + 2 * b = π) (h : sin (a / 2) = 1 / 4) : RHSL [2 * a, b, a + b] :=
  ⟨2 * a, b, a + b, List.Perm.refl _, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ctl_28_C7 a b hrel h)))))))⟩

/-- 77: target `(a, 2a, 2b)` with the same tile, `sin (a/2) = 1/4`: case (6) (not (7)). -/
theorem ctl_77_rhs (a b : ℝ) (h : sin (a / 2) = 1 / 4) : RHSL [a, 2 * a, 2 * b] :=
  ⟨a, 2 * a, 2 * b, List.Perm.refl _, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, 1 / 4, by rw [h]; norm_num⟩)))))⟩

#print axioms reptile_forward
#print axioms thm6_ctl_legs12
#print axioms thm6_ctl_30_60_90
#print axioms clause7_transfer
#print axioms clause7_ctl63
#print axioms clause7_ctl28
#print axioms iso_perm
#print axioms nonreptile_full
#print axioms thm1_forward
#print axioms ctl_99_44_iso
#print axioms ctl_143_rhs
#print axioms ctl_28_63_rhs
#print axioms ctl_77_rhs

end Erdos634.Draft.BeesonOther633H
