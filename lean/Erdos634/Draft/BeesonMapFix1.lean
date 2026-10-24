import Erdos634.Draft.BeesonMap19a
import Erdos634.Draft.BeesonMap22b
import Erdos634.Draft.BeesonT15Conv

/-!
# Beeson map, fix 1: stronger statements for audit gaps G13 and G14

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Thm 15, Cor 6, Lemma 8), Beeson-Rosu, Beeson-Zhang, Zhang,
Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

* G13: `cor6_M_exists_unc_full`, `thm15_converse_M_unc_full` keep the tile side conditions (a,b,c) and the target side
  conditions that the underlying constructions prove (the weaker `BeesonMap19a` forms discard them).  The older theorems are kept.
* G14: `l8_boundary_vertex_mult` states the multiplicities as counts of tiles at `p` with local angle alpha, beta, gamma: each is 1.
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.BeesonColoring Erdos634.BeesonColoring.Cor7 Erdos634.BeesonT15Conv

namespace Erdos634.Draft.BeesonMapFix1

open Erdos634.Draft.BeesonMap19a

/-- **Cor 6 existence with `M`, no `alpha` hypothesis, with the printed side conditions**: tile `(a,b,c)` (sides opposite
as `c,b,a` on points `01,02,12`) and target sides `(L c^2, L b (b+2c), L c (b+c))`. -/
theorem cor6_M_exists_unc_full (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (h : a * a + c * b = c * c)
    (hg : Nat.gcd (Nat.gcd a b) c = 1) :
    ∃ L : ℕ, 0 < L ∧ ∃ (T : Tri) (E : CongruentDissection (L * L * ((b + c) * (b + 2 * c)))),
      E.model = T ∧ dist (T.pts 0) (T.pts 1) ^ 2 = (c : ℝ) ^ 2 ∧ dist (T.pts 0) (T.pts 2) ^ 2 = (b : ℝ) ^ 2 ∧
      dist (T.pts 1) (T.pts 2) ^ 2 = (a : ℝ) ^ 2 ∧
      dist (E.target.pts 0) (E.target.pts 1) ^ 2 = ((L * c ^ 2 : ℕ) : ℝ) ^ 2 ∧
      dist (E.target.pts 0) (E.target.pts 2) ^ 2 = ((L * b * (b + 2 * c) : ℕ) : ℝ) ^ 2 ∧
      dist (E.target.pts 1) (E.target.pts 2) ^ 2 = ((L * c * (b + c) : ℕ) : ℝ) ^ 2 ∧
      ∃ M : ℤ, M = (L : ℤ) * (b + c - a) ∧ 0 < M :=
  cor6_M_exists a b c ha hb h hg (tile_alpha_irr a b c ha hb h)

/-- **Thm 15 converse with `M`, no `alpha` hypothesis, with side conditions.** -/
theorem thm15_converse_M_unc_full (a b c t : ℕ) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (h : a * a + c * b = c * c)
    (hcb : c < 2 * b) :
    ∃ (T : Tri) (E : CongruentDissection (t * t * ((Nat.lcm a c / c) * (Nat.lcm a c / c) * ((b + c) * (b + 2 * c))))),
      E.model = T ∧ dist (T.pts 0) (T.pts 1) ^ 2 = (c : ℝ) ^ 2 ∧ dist (T.pts 0) (T.pts 2) ^ 2 = (b : ℝ) ^ 2 ∧
      dist (T.pts 1) (T.pts 2) ^ 2 = (a : ℝ) ^ 2 ∧
      dist (E.target.pts 0) (E.target.pts 1) ^ 2 = ((t * (Nat.lcm a c / c) * c ^ 2 : ℕ) : ℝ) ^ 2 ∧
      dist (E.target.pts 0) (E.target.pts 2) ^ 2 = ((t * (Nat.lcm a c / c) * b * (b + 2 * c) : ℕ) : ℝ) ^ 2 ∧
      dist (E.target.pts 1) (E.target.pts 2) ^ 2 = ((t * (Nat.lcm a c / c) * c * (b + c) : ℕ) : ℝ) ^ 2 ∧
      ∃ M : ℤ, M = ((t * (Nat.lcm a c / c) : ℕ) : ℤ) * (b + c - a) ∧ 0 < M := by
  have hα := tile_alpha_irr a b c ha hb h
  have hcpos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · subst h0; simp at h; omega
    · exact h0
  have hj : 0 < Nat.lcm a c / c :=
    Nat.div_pos (Nat.le_of_dvd (Nat.lcm_pos ha hcpos) (Nat.dvd_lcm_right a c)) hcpos
  obtain ⟨T, E, hE, m01, m02, m12, t01, t02, t12⟩ := thm15_converse a b c t ha hb ht h hcb
  have hN : t * t * ((Nat.lcm a c / c) * (Nat.lcm a c / c) * ((b + c) * (b + 2 * c))) =
      (t * (Nat.lcm a c / c)) * (t * (Nat.lcm a c / c)) * ((b + c) * (b + 2 * c)) := by ring
  obtain ⟨M, hM, hMp, -⟩ := Erdos634.BeesonColoring.Cor6M.cor6_M a b c (t * (Nat.lcm a c / c)) ha hb
    (Nat.mul_pos ht hj) h hN hα E
    (by rw [hE]; exact m01) (by rw [hE]; exact m02) (by rw [hE]; exact m12)
    (by simpa [Nat.mul_assoc] using t01) (by simpa [Nat.mul_assoc] using t02) (by simpa [Nat.mul_assoc] using t12)
  exact ⟨T, E, hE, m01, m02, m12, t01, t02, t12, M, hM, hMp⟩

/-- witness (all hypotheses hold): tile (2,3,4), `t = 1`. -/
theorem thm15_converse_M_unc_full_wit_234 :
    ∃ (T : Tri) (E : CongruentDissection (1 * 1 * ((Nat.lcm 2 4 / 4) * (Nat.lcm 2 4 / 4) * ((3 + 4) * (3 + 2 * 4))))),
      E.model = T ∧ dist (T.pts 0) (T.pts 1) ^ 2 = ((4 : ℕ) : ℝ) ^ 2 ∧ dist (T.pts 0) (T.pts 2) ^ 2 = ((3 : ℕ) : ℝ) ^ 2 ∧
      dist (T.pts 1) (T.pts 2) ^ 2 = ((2 : ℕ) : ℝ) ^ 2 ∧
      ∃ M : ℤ, M = ((1 * (Nat.lcm 2 4 / 4) : ℕ) : ℤ) * (3 + 4 - 2) ∧ 0 < M := by
  obtain ⟨T, E, hE, m01, m02, m12, -, -, -, M, hM, hMp⟩ :=
    thm15_converse_M_unc_full 2 3 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨T, E, hE, m01, m02, m12, M, hM, hMp⟩

/-- **Lemma 8, opening fact, with multiplicities as printed.**  At a boundary non-corner vertex `p` carrying a `gamma`
angle (`gamma > pi/2`, `alpha/beta` irrational), exactly one tile has local angle `alpha` at `p`, exactly one has `beta`, and
exactly one has `gamma`. -/
theorem l8_boundary_vertex_mult {N : ℕ} (D : CongruentDissection N) (hγ : Real.pi / 2 < mA D 2)
    (hirr : ¬ ∃ q : ℚ, mA D 0 = (q : ℝ) * mA D 1) {p : Plane} (hp : p ∈ frontier D.target.carrier)
    (hv : p ∉ Set.range D.target.pts) (i : Fin N) (hi : (D.tile i).localAngle p = mA D 2) :
    (Finset.univ.filter (fun e : Fin N => (D.tile e).localAngle p = mA D 0)).card = 1 ∧
    (Finset.univ.filter (fun e : Fin N => (D.tile e).localAngle p = mA D 1)).card = 1 ∧
    (Finset.univ.filter (fun e : Fin N => (D.tile e).localAngle p = mA D 2)).card = 1 := by
  classical
  have hsum := Erdos634.PinPlumbing.pin_angle_sum D.toDissection hp hv
  have hα : 0 < mA D 0 := Erdos634.MarchFlank.cornerAngle_pos D.model 0
  have hβ : 0 < mA D 1 := Erdos634.MarchFlank.cornerAngle_pos D.model 1
  have hγp : 0 < mA D 2 := Erdos634.MarchFlank.cornerAngle_pos D.model 2
  have hγlt : mA D 2 < Real.pi := Erdos634.RouteOneVertexKill.cornerAngle_lt_pi D.model 2
  have hmsum := mA_sum D
  have hpi := Real.pi_pos
  have hAlt : mA D 0 < Real.pi / 2 := by linarith
  have hBlt : mA D 1 < Real.pi / 2 := by linarith
  have hAB : mA D 0 ≠ mA D 1 := by
    intro h; exact hirr ⟨1, by rw [h]; simp⟩
  have hAC : mA D 0 ≠ mA D 2 := by intro h; linarith
  have hBC : mA D 1 ≠ mA D 2 := by intro h; linarith
  have hcases : ∀ e ∈ (Finset.univ : Finset (Fin N)), (D.tile e).localAngle p = 0 ∨
      (D.tile e).localAngle p = mA D 0 ∨ (D.tile e).localAngle p = mA D 1 ∨ (D.tile e).localAngle p = mA D 2 := by
    intro e _
    have hle : (D.tile e).localAngle p ≤ Real.pi := by
      have := Finset.single_le_sum (f := fun i => (D.tile i).localAngle p)
        (fun i _ => (D.tile i).localAngle_nonneg _) (Finset.mem_univ e)
      simp only at this
      linarith
    have hnotpi : (D.tile e).localAngle p ≠ Real.pi := by
      intro hpe
      by_cases hei : e = i
      · subst hei; rw [hi] at hpe; linarith
      · have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => (D.tile k).localAngle p)
          (Finset.subset_univ {e, i}) (fun k _ _ => (D.tile k).localAngle_nonneg p)
        rw [Finset.sum_pair hei] at h2
        simp only at h2
        rw [hpe, hi] at h2
        linarith
    rcases tile_localAngle_cases D e p with h | h | h | h | h | h
    · right; left; exact h
    · right; right; left; exact h
    · right; right; right; exact h
    · exact absurd h hnotpi
    · exfalso; linarith
    · left; exact h
  -- pointwise split
  have hsplit : ∀ e ∈ (Finset.univ : Finset (Fin N)), (D.tile e).localAngle p =
      (if (D.tile e).localAngle p = mA D 0 then mA D 0 else 0) +
      (if (D.tile e).localAngle p = mA D 1 then mA D 1 else 0) +
      (if (D.tile e).localAngle p = mA D 2 then mA D 2 else 0) := by
    intro e he
    rcases hcases e he with h | h | h | h
    · rw [h, if_neg hα.ne, if_neg hβ.ne, if_neg hγp.ne]; ring
    · rw [h]; simp [hAB, hAC]
    · rw [h]; simp [hAB.symm, hBC]
    · rw [h]; simp [hAC.symm, hBC.symm]
  have hcount : ∑ e : Fin N, (D.tile e).localAngle p =
      ((Finset.univ.filter (fun e : Fin N => (D.tile e).localAngle p = mA D 0)).card : ℝ) * mA D 0 +
      ((Finset.univ.filter (fun e : Fin N => (D.tile e).localAngle p = mA D 1)).card : ℝ) * mA D 1 +
      ((Finset.univ.filter (fun e : Fin N => (D.tile e).localAngle p = mA D 2)).card : ℝ) * mA D 2 := by
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
  rw [hsum] at hcount
  have hz : 1 ≤ (Finset.univ.filter (fun e : Fin N => (D.tile e).localAngle p = mA D 2)).card :=
    Finset.card_pos.mpr ⟨i, by simp [hi]⟩
  generalize (Finset.univ.filter (fun e : Fin N => (D.tile e).localAngle p = mA D 0)).card = x at hcount ⊢
  generalize (Finset.univ.filter (fun e : Fin N => (D.tile e).localAngle p = mA D 1)).card = y at hcount ⊢
  generalize (Finset.univ.filter (fun e : Fin N => (D.tile e).localAngle p = mA D 2)).card = z at hcount hz ⊢
  have hz1 : z = 1 := by
    by_contra hne
    have hz2 : (2 : ℝ) ≤ z := by
      have : 2 ≤ z := by omega
      exact_mod_cast this
    have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
    have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y
    nlinarith [mul_nonneg hx0 hα.le, mul_nonneg hy0 hβ.le]
  subst hz1
  have key : ((x : ℝ) - 1) * mA D 0 = (1 - (y : ℝ)) * mA D 1 := by
    push_cast at hcount; nlinarith
  by_cases hx1 : (x : ℝ) = 1
  · have hy : (y : ℝ) = 1 := by
      rw [hx1] at key
      have : (1 - (y : ℝ)) * mA D 1 = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact absurd h hβ.ne'
    exact ⟨by exact_mod_cast hx1, by exact_mod_cast hy, rfl⟩
  · exfalso
    apply hirr
    have hd : ((x : ℝ) - 1) ≠ 0 := fun h => hx1 (by linarith)
    refine ⟨((1 - (y : ℚ)) / ((x : ℚ) - 1)), ?_⟩
    push_cast
    field_simp
    linarith

end Erdos634.Draft.BeesonMapFix1

#print axioms Erdos634.Draft.BeesonMapFix1.cor6_M_exists_unc_full
#print axioms Erdos634.Draft.BeesonMapFix1.thm15_converse_M_unc_full
#print axioms Erdos634.Draft.BeesonMapFix1.thm15_converse_M_unc_full_wit_234
#print axioms Erdos634.Draft.BeesonMapFix1.l8_boundary_vertex_mult
