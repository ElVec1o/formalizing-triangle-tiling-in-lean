import Mathlib
import Erdos634.Draft.LaczFormal23I
import Erdos634.Draft.LaczFormal23B

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 23 (B5), part L: arithmetic preliminaries for the conjugate angles

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), (20)-(22), p.297), Beeson-Zhang.

* `exists_common_den`: finitely many positive rationals are `A_l / n` with a common `n`.
* `lcot_add_nat_pi`, `lcot_pi_sub`: `cot(x + q pi) = cot x`, `cot(pi - x) = - cot x`.
* `conj_angle_formula`: an angle in `(0,pi)` whose cotangent is `eps * cot(pi r/n)` (`0 < r < n`, `eps = +-1`) is `pi r/n` (`eps = 1`)
  or `pi (n-r)/n` (`eps = -1`).
* `angleAt_sum`: the three corner angles of a tile sum to `pi`.
-/

open Erdos634.Geometry Erdos634.TilePlacement
open Erdos634.Laczkovich.L1990A (lcot)

namespace Erdos634.Laczkovich.L23L

open Erdos634.Laczkovich.L23I

theorem exists_common_den (q : Fin 3 → ℚ) (hq : ∀ l, 0 < q l) :
    ∃ n : ℕ, 0 < n ∧ ∃ A : Fin 3 → ℕ, ∀ l, q l = (A l : ℚ) / n := by
  refine ⟨(q 0).den * (q 1).den * (q 2).den, by positivity, ?_⟩
  have key : ∀ l : Fin 3, (q l).den ∣ (q 0).den * (q 1).den * (q 2).den := by
    have k0 : (q 0).den ∣ (q 0).den * (q 1).den * (q 2).den := ⟨(q 1).den * (q 2).den, by ring⟩
    have k1 : (q 1).den ∣ (q 0).den * (q 1).den * (q 2).den := ⟨(q 0).den * (q 2).den, by ring⟩
    have k2 : (q 2).den ∣ (q 0).den * (q 1).den * (q 2).den := ⟨(q 0).den * (q 1).den, by ring⟩
    intro l
    fin_cases l
    exacts [k0, k1, k2]
  refine ⟨fun l => (q l).num.toNat * (((q 0).den * (q 1).den * (q 2).den) / (q l).den), fun l => ?_⟩
  obtain ⟨t, ht⟩ := key l
  have hd : 0 < (q l).den := (q l).den_pos
  have hn : ((q l).num.toNat : ℤ) = (q l).num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hq l).le)
  have hdiv : ((q 0).den * (q 1).den * (q 2).den) / (q l).den = t := by
    rw [ht]; exact Nat.mul_div_cancel_left _ hd
  beta_reduce
  rw [hdiv]
  have hq' : q l = (q l).num / (q l).den := (Rat.num_div_den _).symm
  have hn' : (((q l).num.toNat : ℕ) : ℚ) = (q l).num := by exact_mod_cast hn
  have ht' : ((q 0).den : ℚ) * (q 1).den * (q 2).den = (q l).den * t := by exact_mod_cast ht
  push_cast
  rw [ht', hn']
  have : ((q l).den : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have htne : (t : ℚ) ≠ 0 := by
    have hp : 0 < (q 0).den * (q 1).den * (q 2).den := by positivity
    have : t ≠ 0 := by rintro rfl; rw [ht] at hp; simp at hp
    exact_mod_cast this
  conv_lhs => rw [hq']
  field_simp

theorem lcot_add_pi (x : ℝ) : lcot (x + Real.pi) = lcot x := by
  unfold lcot
  rw [Real.cos_add_pi, Real.sin_add_pi]
  rw [neg_div_neg_eq]

theorem lcot_add_nat_pi (x : ℝ) (q : ℕ) : lcot (x + q * Real.pi) = lcot x := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show x + ((q + 1 : ℕ) : ℝ) * Real.pi = (x + q * Real.pi) + Real.pi by push_cast; ring, lcot_add_pi, ih]

theorem lcot_pi_sub (x : ℝ) : lcot (Real.pi - x) = - lcot x := by
  unfold lcot
  rw [Real.cos_pi_sub, Real.sin_pi_sub, neg_div]

/-- The conjugate angle formula (22). -/
theorem conj_angle_formula {n r : ℕ} (hr0 : 0 < r) (hrn : r < n) {ang ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hang : 0 < ang ∧ ang < Real.pi) (h : lcot ang = ε * lcot (Real.pi * r / n)) :
    (ε = 1 ∧ ang = Real.pi * r / n) ∨ (ε = -1 ∧ ang = Real.pi * (n - r : ℕ) / n) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hrr : (0 : ℝ) < r := by exact_mod_cast hr0
  have hrn' : (r : ℝ) < n := by exact_mod_cast hrn
  rcases hε with rfl | rfl
  · left
    refine ⟨rfl, angle_eq_of_lcot_eq hang ⟨by positivity, ?_⟩ (by rw [h]; ring)⟩
    rw [div_lt_iff₀ hn]; nlinarith [Real.pi_pos]
  · right
    refine ⟨rfl, angle_eq_of_lcot_eq hang ⟨?_, ?_⟩ ?_⟩
    · have : ((n - r : ℕ) : ℝ) = n - r := by push_cast [Nat.cast_sub hrn.le]; ring
      rw [this]; apply div_pos _ hn; nlinarith [Real.pi_pos]
    · have : ((n - r : ℕ) : ℝ) = n - r := by push_cast [Nat.cast_sub hrn.le]; ring
      rw [this, div_lt_iff₀ hn]; nlinarith [Real.pi_pos]
    · have : ((n - r : ℕ) : ℝ) = n - r := by push_cast [Nat.cast_sub hrn.le]; ring
      rw [h, show Real.pi * ((n - r : ℕ) : ℝ) / n = Real.pi - Real.pi * r / n by
        rw [this]; field_simp, lcot_pi_sub]; ring

theorem angleAt_sum (T : Tri) : ∑ j, angleAt T j = Real.pi := by
  have := Erdos634.Geometry.cornerAngle_sum T
  simp only [Fin.sum_univ_three, angleAt]
  simpa using this

end Erdos634.Laczkovich.L23L
