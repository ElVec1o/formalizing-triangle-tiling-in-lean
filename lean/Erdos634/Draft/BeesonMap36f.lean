import Mathlib
import Erdos634.Draft.BeesonMap36e

/-!
# Beeson 1206.1974 v7, Theorem 7.8 (iv), the last paragraph of the printed proof (batch 36f)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemmas 4.2, 4.5, 7.5, Theorem 7.8), Beeson-Rosu, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

`sumsq_of_ratmult`: if `a = x lam`, `b = z lam` (`x, z` rational), `a^2 + b^2 = 1` and `2 lam^2 = N`, then `N` is a sum of two integer
squares (printed: `2N = (xN)^2 + (zN)^2`, then Lemma 4.5 and Lemma 4.2; here in one step by `padicValNat` and
`Nat.eq_sq_add_sq_iff`: from `(x1^2 + z1^2) N = 2 d^2` with `x = x1/d`, `z = z1/d`).

`Lemma75iStmt` is the printed Lemma 7.5(i) for an irrational angle (`a`, `b` rational multiples of `lam`), as a Prop: it is NOT proved
(its proof needs Beeson Cor 7.3, the link graph `Gamma_c` of Lemma 7.2, and the second alternative of Lemma 7.4).
`thm78_real_full` / `c79_two_real` derive the full printed Theorem 7.8 and the second clause of Corollary 7.9 from it.
-/

open scoped Classical

namespace Erdos634.BeesonMap36

open Erdos634.Geometry Erdos634.Draft.LaczFormal Erdos634.Draft.TheoremPConditional Erdos634.EdgeWordConversion
  Erdos634.BeesonMap24c

theorem sumsq_of_ratmult {lam : ℝ} {N : ℕ} (hN : 0 < N) (hlam : 2 * lam ^ 2 = N)
    {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) {x z : ℚ} (ha : a = x * lam) (hb : b = z * lam) :
    ∃ u v : ℕ, N = u ^ 2 + v ^ 2 := by
  have h1 : ((x ^ 2 + z ^ 2) * N : ℚ) = 2 := by
    have h0 : (x : ℝ) ^ 2 * lam ^ 2 + (z : ℝ) ^ 2 * lam ^ 2 = 1 := by
      rw [ha, hb] at hab; nlinarith
    have h2 : (((x ^ 2 + z ^ 2) * N : ℚ) : ℝ) = 2 := by
      push_cast; nlinarith [hlam]
    exact_mod_cast h2
  obtain ⟨X, Dx, hDx, hx⟩ : ∃ (X : ℤ) (D : ℕ), 0 < D ∧ x = (X : ℚ) / D :=
    ⟨x.num, x.den, x.den_pos, (Rat.num_div_den x).symm⟩
  obtain ⟨Z, Dz, hDz, hz⟩ : ∃ (Z : ℤ) (D : ℕ), 0 < D ∧ z = (Z : ℚ) / D :=
    ⟨z.num, z.den, z.den_pos, (Rat.num_div_den z).symm⟩
  have hDx' : (Dx : ℚ) ≠ 0 := by exact_mod_cast hDx.ne'
  have hDz' : (Dz : ℚ) ≠ 0 := by exact_mod_cast hDz.ne'
  have e : (((X * Dz : ℤ) : ℚ) ^ 2 + ((Z * Dx : ℤ) : ℚ) ^ 2) * N = 2 * ((Dx * Dz : ℕ) : ℚ) ^ 2 := by
    rw [hx, hz] at h1
    push_cast
    have : ((X : ℚ) * Dz) ^ 2 + ((Z : ℚ) * Dx) ^ 2 = (((X : ℚ) / Dx) ^ 2 + ((Z : ℚ) / Dz) ^ 2) * ((Dx : ℚ) * Dz) ^ 2 := by
      field_simp
    rw [this]
    calc (((X : ℚ) / Dx) ^ 2 + ((Z : ℚ) / Dz) ^ 2) * ((Dx : ℚ) * Dz) ^ 2 * N
        = (((X : ℚ) / Dx) ^ 2 + ((Z : ℚ) / Dz) ^ 2) * N * ((Dx : ℚ) * Dz) ^ 2 := by ring
      _ = 2 * ((Dx : ℚ) * Dz) ^ 2 := by rw [h1]
  set S : ℕ := (X * Dz).natAbs ^ 2 + (Z * Dx).natAbs ^ 2 with hS
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = Dx * Dz := ⟨_, rfl⟩
  rw [← hd] at e
  have hNS : N * S = 2 * d ^ 2 := by
    have key : ∀ n : ℤ, (((n.natAbs ^ 2 : ℕ)) : ℚ) = (n : ℚ) ^ 2 := by
      intro n
      have h' : ((n.natAbs ^ 2 : ℕ) : ℤ) = n ^ 2 := by
        have := Int.natAbs_sq n
        exact_mod_cast this
      rw [show ((n.natAbs ^ 2 : ℕ) : ℚ) = (((n.natAbs ^ 2 : ℕ) : ℤ) : ℚ) by simp, h']
      push_cast; ring
    have h3 : ((S : ℕ) : ℚ) = ((X * Dz : ℤ) : ℚ) ^ 2 + ((Z * Dx : ℤ) : ℚ) ^ 2 := by
      rw [hS, Nat.cast_add, key, key]
    have : ((N * S : ℕ) : ℚ) = ((2 * d ^ 2 : ℕ) : ℚ) := by
      rw [Nat.cast_mul, h3]
      push_cast at e ⊢
      linarith [e]
    exact_mod_cast this
  have hd0 : 0 < d := hd ▸ Nat.mul_pos hDx hDz
  have hS0 : S ≠ 0 := by
    intro h0; rw [h0] at hNS; simp at hNS; omega
  rw [Nat.eq_sq_add_sq_iff]
  intro q hq h3
  have hqp : q.Prime := (Nat.mem_primeFactors.mp hq).1
  haveI : Fact q.Prime := ⟨hqp⟩
  have hq2 : q ≠ 2 := by omega
  have hv2 : padicValNat q 2 = 0 := padicValNat.eq_zero_of_not_dvd (fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp h))
  have hvS : Even (padicValNat q S) := by
    by_cases hqS : q ∈ S.primeFactors
    · exact (Nat.eq_sq_add_sq_iff.mp ⟨(X * Dz).natAbs, (Z * Dx).natAbs, hS⟩) q hqS h3
    · have : ¬ q ∣ S := fun h => hqS (Nat.mem_primeFactors.mpr ⟨hqp, h, hS0⟩)
      rw [padicValNat.eq_zero_of_not_dvd this]; exact Even.zero
  have hN0 : N ≠ 0 := hN.ne'
  have hv := congrArg (padicValNat q) hNS
  rw [padicValNat.mul hN0 hS0, padicValNat.mul (by norm_num) (pow_ne_zero 2 hd0.ne'), padicValNat.pow 2 hd0.ne', hv2] at hv
  obtain ⟨r, hr⟩ := hvS
  exact ⟨padicValNat q d - r, by omega⟩

/-- Printed Lemma 7.5(i) for an irrational angle, in the position of `BeesonFan3.l74_full` (proved: `BeesonL86.lemma75iStmt_proved`; in this file it is still only the statement). -/
def Lemma75iStmt : Prop :=
  ∀ {N : ℕ} (D : CongruentDissection N) {lam : ℝ}, Irrational lam → 0 < lam → 2 * lam ^ 2 = N →
    sideLen D 0 ^ 2 + sideLen D 1 ^ 2 = sideLen D 2 ^ 2 → sideLen D 2 = 1 →
    dist (D.target.pts 0) (D.target.pts 1) = dist (D.target.pts 1) (D.target.pts 2) →
    D.target.angleAt 0 = D.model.angleAt 0 → D.model.angleAt 1 = Real.pi / 2 →
    IrrPi (D.model.angleAt 2) → ∃ x z : ℚ, sideLen D 0 = x * lam ∧ sideLen D 1 = z * lam

/-- **Beeson Theorem 7.8 in full**, from `Lemma75iStmt`: the irrational branch ends in `N` even and a sum of two squares. -/
theorem thm78_real_full (hL : Lemma75iStmt) {N : ℕ} (D : CongruentDissection N)
    (hiso : ∃ i j : Fin 3, i ≠ j ∧ D.target.angleAt i = D.target.angleAt j) (hne : ¬ Equilateral D)
    {α β : ℝ} (ht : TileAngles D α β (Real.pi / 2)) : Thm78Conc N := by
  rcases thm78_real D hiso hne ht with h | ⟨a, b, hab, hg, hirr, hev, h2⟩
  · exact h
  · right; right; right
    refine ⟨hev, ?_⟩
    have hN0 : 0 < N := N_pos D
    obtain ⟨D', hright, hc, hiso', hbase, m0, m1, m2, t0, t2, t1⟩ := normal_form D hab hg
    set lam : ℝ := Real.sqrt ((N : ℝ) / 2) with hlamdef
    have hlam0 : 0 < lam := Real.sqrt_pos.mpr (by positivity)
    have hlam : 2 * lam ^ 2 = N := by
      rw [hlamdef, Real.sq_sqrt (by positivity)]; ring
    have hlirr : Irrational lam := by
      intro hr
      obtain ⟨r, hr⟩ := hr
      apply h2
      have hsq : ((2 * N : ℕ) : ℚ) = (2 * r) * (2 * r) := by
        have : ((2 * N : ℕ) : ℝ) = ((2 * r : ℚ) : ℝ) * ((2 * r : ℚ) : ℝ) := by
          push_cast; rw [hr]; nlinarith [hlam]
        exact_mod_cast this
      obtain ⟨m, hm⟩ := Rat.isSquare_natCast_iff.mp (⟨2 * r, hsq⟩ : IsSquare ((2 * N : ℕ) : ℚ))
      exact two_of_sq hm
    have hα : IrrPi (D'.model.angleAt 2) := by rw [m2]; exact hirr
    obtain ⟨x, z, hxa, hzb⟩ := hL D' hlirr hlam0 hlam hright hc hiso' hbase m1 hα
    refine sumsq_of_ratmult hN0 hlam ?_ hxa hzb
    have : sideLen D' 0 ^ 2 + sideLen D' 1 ^ 2 = 1 := by rw [hright, hc]; norm_num
    exact this

/-- **Printed Corollary 7.9, both clauses**, from `Lemma75iStmt` (the second: `N = 2p`, `p = 3 (mod 4)` prime, forces `N = 6`). -/
theorem c79_two_real (hL : Lemma75iStmt) {N p : ℕ} (D : CongruentDissection N)
    (hiso : ∃ i j : Fin 3, i ≠ j ∧ D.target.angleAt i = D.target.angleAt j) (hne : ¬ Equilateral D)
    {α β : ℝ} (ht : TileAngles D α β (Real.pi / 2)) (hp : p.Prime) (hN : N = 2 * p) (h4 : p % 4 = 3) : N = 6 :=
  c79_two_prime (thm78_real_full hL D hiso hne ht) hp hN h4

#print axioms Erdos634.BeesonMap36.sumsq_of_ratmult
#print axioms Erdos634.BeesonMap36.thm78_real_full
#print axioms Erdos634.BeesonMap36.c79_two_real

end Erdos634.BeesonMap36
