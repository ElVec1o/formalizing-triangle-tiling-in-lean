import Mathlib
import Erdos634.Draft.LaczFormal23P

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 23 (B5), part Q: Step I, the candidate list from the vertex equations

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), proof of Theorem 23, pp.297-299), Beeson-Zhang.

`stepI`: let `theta_l = n * (angle_l / pi)` be natural numbers (positive, summing to `n`, none equal to `n/2`), `cnt V l` the number of
corners with label `l` at the vertex `V` (finite type `X`), with totals independent of `l`, the vertex equations
`2 sum_l cnt V l theta_l in {n, 2n, 4n}`, the corner `o` with `2 sum_l cnt o l theta_l = n`, and a label `l0` with at least two corners at `o`
and `theta_l0 in {n/6, n/4}`.  Then the sorted triple `theta/n` is one of the fourteen candidates of (26)-(27) (`L23P.L14q`).
-/

namespace Erdos634.Laczkovich.L23Q

open Erdos634.Laczkovich.L23P

/-- the candidate list, in some order of the three labels -/
def L14s (n : ℕ) (θ : Fin 3 → ℕ) : Prop :=
  ∃ ρ : Equiv.Perm (Fin 3), L14q ((θ (ρ 0) : ℚ) / n) ((θ (ρ 1) : ℚ) / n) ((θ (ρ 2) : ℚ) / n)

theorem perm3_cases : ∀ ρ : Equiv.Perm (Fin 3),
    (ρ 0 = 0 ∧ ρ 1 = 1 ∧ ρ 2 = 2) ∨ (ρ 0 = 0 ∧ ρ 1 = 2 ∧ ρ 2 = 1) ∨ (ρ 0 = 1 ∧ ρ 1 = 0 ∧ ρ 2 = 2) ∨
    (ρ 0 = 1 ∧ ρ 1 = 2 ∧ ρ 2 = 0) ∨ (ρ 0 = 2 ∧ ρ 1 = 0 ∧ ρ 2 = 1) ∨ (ρ 0 = 2 ∧ ρ 1 = 1 ∧ ρ 2 = 0) := by
  decide

/-- A vertex with total angle `pi/2` carries no corner of the largest angle. -/
theorem corner_r_zero (n x y z p q r : ℕ) (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z) (hs : x + y + z = n)
    (hz : 2 * z ≠ n) (he : 2 * (p * x + q * y + r * z) = n) : r = 0 := by
  by_contra hr
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr
  rcases Nat.lt_or_ge r 2 with h2 | h2
  · have h1 : r = 1 := by omega
    subst h1
    rcases Nat.eq_zero_or_pos p with hp | hp
    · rcases Nat.eq_zero_or_pos q with hq | hq
      · subst hp; subst hq; omega
      · have : y ≤ q * y := Nat.le_mul_of_pos_left y hq
        omega
    · have : x ≤ p * x := Nat.le_mul_of_pos_left x hp
      omega
  · have : 2 * z ≤ r * z := Nat.mul_le_mul_right z h2
    omega

theorem stepI {X : Type*} [Fintype X] (n : ℕ) (θ : Fin 3 → ℕ) (cnt : X → Fin 3 → ℕ) (o : X)
    (hpos : ∀ l, 0 < θ l) (hsum : θ 0 + θ 1 + θ 2 = n) (hnr : ∀ l, 2 * θ l ≠ n)
    (htot : ∀ l, ∑ V, cnt V l = ∑ V, cnt V 0)
    (hve : ∀ V, 2 * ∑ l, cnt V l * θ l = n ∨ 2 * ∑ l, cnt V l * θ l = 2 * n ∨
      2 * ∑ l, cnt V l * θ l = 4 * n)
    (ho : 2 * ∑ l, cnt o l * θ l = n)
    (hC : ∃ l0, 2 ≤ cnt o l0 ∧ (6 * θ l0 = n ∨ 4 * θ l0 = n)) : L14s n θ := by
  classical
  obtain ⟨ρ, hmono⟩ : ∃ ρ : Equiv.Perm (Fin 3), Monotone (θ ∘ ρ) := ⟨Tuple.sort θ, Tuple.monotone_sort θ⟩
  have h01 : θ (ρ 0) ≤ θ (ρ 1) := hmono (by decide)
  have h12 : θ (ρ 1) ≤ θ (ρ 2) := hmono (by decide)
  set x := θ (ρ 0) with hxdef
  set y := θ (ρ 1) with hydef
  set z := θ (ρ 2) with hzdef
  have hx : 0 < x := hpos _
  have hsum' : x + y + z = n := by
    have := Equiv.sum_comp ρ θ
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at this
    omega
  have hz : 2 * z ≠ n := hnr _
  have hn : 0 < n := by omega
  have hS : ∀ V, ∑ l, cnt V l * θ l = cnt V (ρ 0) * x + cnt V (ρ 1) * y + cnt V (ρ 2) * z := by
    intro V
    rw [← Equiv.sum_comp ρ (fun l => cnt V l * θ l), Fin.sum_univ_three]
  have hve' : ∀ V, 2 * (cnt V (ρ 0) * x + cnt V (ρ 1) * y + cnt V (ρ 2) * z) = n ∨
      2 * (cnt V (ρ 0) * x + cnt V (ρ 1) * y + cnt V (ρ 2) * z) = 2 * n ∨
      2 * (cnt V (ρ 0) * x + cnt V (ρ 1) * y + cnt V (ρ 2) * z) = 4 * n := by
    intro V; rw [← hS V]; exact hve V
  have ho' : 2 * (cnt o (ρ 0) * x + cnt o (ρ 1) * y + cnt o (ρ 2) * z) = n := by rw [← hS o]; exact ho
  have hr0 := corner_r_zero n x y z _ _ _ hx h01 h12 hsum' hz ho'
  -- totals
  have htot' : ∀ j : Fin 3, ∑ V, cnt V (ρ j) = ∑ V, cnt V (ρ 0) := by
    intro j
    rw [htot (ρ j), htot (ρ 0)]
  -- a vertex with p + q < 2 r
  obtain ⟨V1, hV1⟩ : ∃ V1, cnt V1 (ρ 0) + cnt V1 (ρ 1) < 2 * cnt V1 (ρ 2) := by
    by_contra hno
    push Not at hno
    have hlt : ∑ V, 2 * cnt V (ρ 2) < ∑ V, (cnt V (ρ 0) + cnt V (ρ 1)) := by
      apply Finset.sum_lt_sum (fun V _ => hno V)
      refine ⟨o, Finset.mem_univ _, ?_⟩
      rw [hr0]
      by_contra h0
      push Not at h0
      have : cnt o (ρ 0) = 0 := by omega
      have : cnt o (ρ 1) = 0 := by omega
      simp_all
    rw [← Finset.mul_sum, Finset.sum_add_distrib, htot' 2, htot' 1] at hlt
    omega
  set p := cnt V1 (ρ 0) with hp
  set q := cnt V1 (ρ 1) with hq
  set r := cnt V1 (ρ 2) with hr
  have hr1 : 0 < r := by omega
  -- the value of the vertex V1
  have hv1 := hve' V1
  rw [← hp, ← hq, ← hr] at hv1
  have hv : ∃ v, (v = 1 ∨ v = 2) ∧ p * x + q * y + r * z = v * n := by
    rcases hv1 with h | h | h
    · exfalso
      have := corner_r_zero n x y z p q r hx h01 h12 hsum' hz h
      omega
    · exact ⟨1, Or.inl rfl, by omega⟩
    · exact ⟨2, Or.inr rfl, by omega⟩
  obtain ⟨v, hv, heq0⟩ := hv
  -- subtract the minimum
  set u := min p (min q r) with hu
  have hpu : u ≤ p := by omega
  have hqu : u ≤ q := by omega
  have hru : u ≤ r := by omega
  obtain ⟨p', hp'⟩ : ∃ p', p = p' + u := ⟨p - u, by omega⟩
  obtain ⟨q', hq'⟩ : ∃ q', q = q' + u := ⟨q - u, by omega⟩
  obtain ⟨r', hr'⟩ : ∃ r', r = r' + u := ⟨r - u, by omega⟩
  have hlt' : p' + q' < 2 * r' := by omega
  have hpq : p' = 0 ∨ q' = 0 := by omega
  have hr'pos : 0 < r' := by omega
  have heq1 : p' * x + q' * y + r' * z + u * n = v * n := by
    rw [hp', hq', hr'] at heq0
    calc p' * x + q' * y + r' * z + u * n = (p' + u) * x + (q' + u) * y + (r' + u) * z := by
          rw [← hsum']; ring
      _ = v * n := heq0
  have hz0 : 0 < z := by omega
  have huv : u < v := by
    have : 0 < r' * z := Nat.mul_pos hr'pos hz0
    have h2 : u * n < v * n := by
      have := Nat.zero_le (p' * x)
      have := Nat.zero_le (q' * y)
      linarith
    exact lt_of_mul_lt_mul_right h2 (Nat.zero_le n)
  obtain ⟨v', hv'⟩ : ∃ v', v = u + v' := ⟨v - u, by omega⟩
  have hv'12 : v' = 1 ∨ v' = 2 := by omega
  have heq2 : p' * x + q' * y + r' * z = v' * n := by
    rw [hv'] at heq1
    linarith
  -- the base condition
  have hb : 6 * x = n ∨ 4 * x = n ∨ 6 * y = n ∨ 4 * y = n := by
    obtain ⟨l0, hl0, hb0⟩ := hC
    obtain ⟨j, hj⟩ := ρ.surjective l0
    subst hj
    fin_cases j
    · rcases hb0 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases hb0 with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · exfalso; simp only [Fin.reduceFinMk, Fin.isValue] at hl0; omega
  -- rational form
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
  refine ⟨ρ, stepI_core ((x : ℚ) / n) ((y : ℚ) / n) ((z : ℚ) / n) p' q' r' v' ?_ ?_ ?_ ?_ ?_ hpq hlt'
    hv'12 ?_ ?_⟩
  · positivity
  · exact div_le_div_of_nonneg_right (by exact_mod_cast h01) hnQ.le
  · exact div_le_div_of_nonneg_right (by exact_mod_cast h12) hnQ.le
  · field_simp; exact_mod_cast hsum'
  · intro h
    apply hz
    have : (z : ℚ) * 2 = n := by field_simp at h; linarith
    exact_mod_cast (by linarith : (2 * z : ℚ) = n)
  · have h2 : ((p' * x + q' * y + r' * z : ℕ) : ℚ) = ((v' * n : ℕ) : ℚ) := by rw [heq2]
    push_cast at h2
    field_simp
    linarith
  · rcases hb with h | h | h | h
    · left; field_simp; exact_mod_cast (by omega : x * 6 = n)
    · right; left; field_simp; exact_mod_cast (by omega : x * 4 = n)
    · right; right; left; field_simp; exact_mod_cast (by omega : y * 6 = n)
    · right; right; right; field_simp; exact_mod_cast (by omega : y * 4 = n)

end Erdos634.Laczkovich.L23Q
