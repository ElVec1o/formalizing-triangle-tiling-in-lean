import Erdos634.Draft.Wk79D
import Erdos634.Draft.Wk56B
import Erdos634.Draft.Wk56C
import Erdos634.Draft.Wk56E
import Erdos634.Draft.Wk56N
import Erdos634.Draft.Wk57E
import Erdos634.Draft.Wk72U
import Erdos634.Draft.Wk73U9
import Erdos634.Draft.Wk73U10
import Erdos634.Draft.Wk73U11
import Erdos634.Draft.Wk73U12

/-!
# Wk79E: DCG 19 Theorem 2, `s(R_n) = ∞`, for `3 ≤ n ≤ 12`

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich,
DCG 19 (1998) 411-425, Theorem 2 and Proposition 1; Combinatorica 10 (1990), Theorem 14, Corollary 15.

* `regConv n ρ`: the regular `n`-gon of apothem `ρ` as a `ConvPoly n`; `regConv_carrier`: its carrier is `Wk56.regPoly n ρ`.
* `regPoly_countable`: `s(R_n) ≤ ℵ₀` for every `n ≥ 3`.
* `thm2_s_of`: for every `n ≥ 3`, `Wk56.Thm2Stmt n` (the decomposition into similar symmetric trapezoids) implies `s(R_n) = ℵ₀`.
* `thm2_s`: `s(R_n) = ℵ₀` for `3 ≤ n ≤ 12`.  NOT proved for `n ≥ 13` (the decomposition is missing in Lean).
-/

namespace Erdos634.Draft.Wk79

open scoped Classical Cardinal
open Erdos634.Geometry Erdos634.Draft.Wk56 Erdos634.CertCoord
open Erdos634.Draft.LaczFormal.Thm21
open Erdos634.Draft.Wk66 (sA)
open scoped RealInnerProductSpace

/-- the point at angle `θ` and radius `R` -/
noncomputable def pol (R θ : ℝ) : Plane := mkPt (R * Real.cos θ) (R * Real.sin θ)

theorem pol_add_two_pi (R θ : ℝ) : pol R (θ + 2 * Real.pi) = pol R θ := by
  unfold pol; rw [Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem wvec_apply (n k : ℕ) : wvec n k 0 = Real.cos (2 * Real.pi * k / n) ∧ wvec n k 1 = Real.sin (2 * Real.pi * k / n) := by
  constructor <;> simp [wvec, EuclideanSpace.equiv]

/-- half the central angle -/
noncomputable def hang (n : ℕ) : ℝ := Real.pi / n

/-- circumradius -/
noncomputable def crad (n : ℕ) (ρ : ℝ) : ℝ := ρ / Real.cos (hang n)

/-- the normal angle of side `i` -/
noncomputable def nang (n i : ℕ) : ℝ := 2 * Real.pi * i / n

noncomputable def regV (n : ℕ) (ρ : ℝ) (i : Fin n) : Plane := pol (crad n ρ) (nang n i.val - hang n)

theorem hang_pos {n : ℕ} (hn : 3 ≤ n) : 0 < hang n := by
  have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  exact div_pos Real.pi_pos this

theorem hang_le {n : ℕ} (hn : 3 ≤ n) : hang n ≤ Real.pi / 3 := by
  have : (3 : ℝ) ≤ n := by exact_mod_cast hn
  exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) this

theorem cos_hang_pos {n : ℕ} (hn : 3 ≤ n) : 0 < Real.cos (hang n) := by
  have h1 := hang_pos hn
  have h2 := hang_le hn
  have := Real.pi_pos
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

theorem sin_hang_pos {n : ℕ} (hn : 3 ≤ n) : 0 < Real.sin (hang n) := by
  have h1 := hang_pos hn
  have h2 := hang_le hn
  have := Real.pi_pos
  exact Real.sin_pos_of_pos_of_lt_pi h1 (by linarith)

theorem regV_succ {n : ℕ} [NeZero n] (hn : 3 ≤ n) (ρ : ℝ) (i : Fin n) :
    regV n ρ (i + 1) = pol (crad n ρ) (nang n i.val + hang n) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have h1 : (1 : Fin n).val = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have hv : (i + 1).val = (i.val + 1) % n := by rw [Fin.val_add, h1]
  unfold regV
  rcases Nat.lt_or_ge (i.val + 1) n with h | h
  · rw [hv, Nat.mod_eq_of_lt h]
    congr 1
    unfold nang hang; push_cast; ring
  · have e : i.val + 1 = n := le_antisymm (Nat.succ_le_of_lt i.2) h
    have e0 : (i + 1).val = 0 := by rw [hv, e, Nat.mod_self]
    have ei : (i.val : ℝ) = (n : ℝ) - 1 := by
      have : (i.val : ℝ) + 1 = n := by exact_mod_cast e
      linarith
    have : nang n i.val + hang n = (nang n 0 - hang n) + 2 * Real.pi := by
      unfold nang hang; rw [ei]; push_cast; field_simp; ring
    rw [e0, this, pol_add_two_pi]

/-- the side function of side `i` is a positive multiple of `ρ - ⟨w_i, x⟩` -/
theorem side_cross {n : ℕ} [NeZero n] (hn : 3 ≤ n) (ρ : ℝ) (i : Fin n) (x : Plane) :
    cross2 (regV n ρ (i + 1) - regV n ρ i) (x - regV n ρ i)
      = 2 * crad n ρ * Real.sin (hang n) * (ρ - ⟪wvec n i.val, x⟫) := by
  have hc := (cos_hang_pos hn).ne'
  have hρ : crad n ρ * Real.cos (hang n) = ρ := div_mul_cancel₀ _ hc
  rw [regV_succ hn, inner_two, (wvec_apply _ _).1, (wvec_apply _ _).2]
  have ht : 2 * Real.pi * (i.val : ℝ) / n = nang n i.val := rfl
  rw [ht]
  unfold cross2 regV pol
  simp only [PiLp.sub_apply, mkPt_zero, mkPt_one, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
  have pyt := Real.sin_sq_add_cos_sq (nang n i.val)
  generalize crad n ρ = R at hρ ⊢
  subst hρ
  linear_combination (2 * R ^ 2 * Real.sin (hang n) * Real.cos (hang n)) * pyt

theorem inner_wvec_pol (n k : ℕ) (R θ : ℝ) : ⟪wvec n k, pol R θ⟫ = R * Real.cos (θ - nang n k) := by
  rw [inner_two, (wvec_apply _ _).1, (wvec_apply _ _).2]
  have ht : 2 * Real.pi * (k : ℝ) / n = nang n k := rfl
  rw [ht, Real.cos_sub]
  unfold pol
  rw [mkPt_zero, mkPt_one]; ring

theorem cos_lt_cos_of_mid {a θ : ℝ} (ha : 0 < a) (h1 : a < θ) (h2 : θ < 2 * Real.pi - a) :
    Real.cos θ < Real.cos a := by
  rcases le_total θ Real.pi with h | h
  · exact Real.cos_lt_cos_of_nonneg_of_le_pi ha.le h h1
  · rw [← Real.cos_two_pi_sub θ]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi ha.le (by linarith) (by linarith)

/-- every other vertex lies strictly inside the half-plane of side `i` -/
theorem inner_vertex_lt {n : ℕ} [NeZero n] (hn : 3 ≤ n) {ρ : ℝ} (hρ : 0 < ρ) (i j : Fin n) (h1 : j ≠ i) (h2 : j ≠ i + 1) :
    ⟪wvec n i.val, regV n ρ j⟫ < ρ := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hR : 0 < crad n ρ := div_pos hρ (cos_hang_pos hn)
  have hρR : crad n ρ * Real.cos (hang n) = ρ := div_mul_cancel₀ _ (cos_hang_pos hn).ne'
  have hone : (1 : Fin n).val = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  -- the cyclic difference `m = j - i ∈ [2, n - 1]`
  set m : ℕ := (j - i).val with hm
  have hji : j = i + (j - i) := by abel
  have hm0 : m ≠ 0 := by
    intro e
    have : j - i = 0 := Fin.ext (by rw [Fin.val_zero]; exact e)
    exact h1 (sub_eq_zero.mp this)
  have hm1 : m ≠ 1 := by
    intro e
    have : j - i = 1 := Fin.ext (by rw [hone]; exact e)
    exact h2 (by rw [← this]; exact hji)
  have hmn : m < n := (j - i).2
  have hjv : j.val = (i.val + m) % n := by
    conv_lhs => rw [hji]
    rw [Fin.val_add]
  have hang_eq : Real.cos (nang n j.val - hang n - nang n i.val) = Real.cos ((2 * (m : ℝ) - 1) * hang n) := by
    rcases Nat.lt_or_ge (i.val + m) n with h | h
    · rw [Nat.mod_eq_of_lt h] at hjv
      congr 1
      rw [hjv]; unfold nang hang; push_cast; ring
    · have hlt : i.val + m - n < n := by have := i.2; omega
      have e : j.val = i.val + m - n := by
        rw [hjv, Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt hlt]
      have er : (j.val : ℝ) = (i.val : ℝ) + m - n := by
        rw [e, Nat.cast_sub h]; push_cast; ring
      have : nang n j.val - hang n - nang n i.val = (2 * (m : ℝ) - 1) * hang n - 2 * Real.pi := by
        unfold nang hang; rw [er]; field_simp; ring
      rw [this, Real.cos_sub_two_pi]
  unfold regV
  rw [inner_wvec_pol, hang_eq]
  have hlt : Real.cos ((2 * (m : ℝ) - 1) * hang n) < Real.cos (hang n) := by
    have a0 := hang_pos hn
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
    have hmn' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
    have hπ : hang n * n = Real.pi := div_mul_cancel₀ _ hn0
    refine cos_lt_cos_of_mid a0 ?_ ?_
    · nlinarith
    · nlinarith
  have := mul_lt_mul_of_pos_left hlt hR
  linarith

/-- the regular `n`-gon of apothem `ρ` as a convex polygon -/
noncomputable def regConv (n : ℕ) [NeZero n] (hn : 3 ≤ n) (ρ : ℝ) (hρ : 0 < ρ) : ConvPoly n where
  v := regV n ρ
  three_le := hn
  left := by
    intro i j h1 h2
    rw [side_cross hn]
    have hR : 0 < crad n ρ := div_pos hρ (cos_hang_pos hn)
    have hs := sin_hang_pos hn
    have := inner_vertex_lt hn hρ i j h1 h2
    exact mul_pos (by positivity) (by linarith)

theorem regConv_carrier (n : ℕ) [NeZero n] (hn : 3 ≤ n) (ρ : ℝ) (hρ : 0 < ρ) :
    (regConv n hn ρ hρ).carrier = regPoly n ρ := by
  have hR : 0 < crad n ρ := div_pos hρ (cos_hang_pos hn)
  have hs := sin_hang_pos hn
  have hk : 0 < 2 * crad n ρ * Real.sin (hang n) := by positivity
  ext x
  show (∀ i : Fin n, 0 ≤ cross2 (regV n ρ (i + 1) - regV n ρ i) (x - regV n ρ i)) ↔ ∀ k : Fin n, ⟪wvec n k, x⟫ ≤ ρ
  refine forall_congr' (fun i => ?_)
  rw [side_cross hn, mul_nonneg_iff_of_pos_left hk, sub_nonneg]

/-- `s(R_n) ≤ ℵ₀` for every `n ≥ 3` -/
theorem regPoly_countable {n : ℕ} (hn : 3 ≤ n) {ρ : ℝ} (hρ : 0 < ρ) : (sA (regPoly n ρ)).Countable := by
  haveI : NeZero n := ⟨by omega⟩
  rw [← regConv_carrier n hn ρ hρ]
  exact cor15_convex _

/-- the print's reduction in Theorem 2: the decomposition of `R_n` into similar symmetric trapezoids gives `s(R_n) = ℵ₀` -/
theorem thm2_s_of {n : ℕ} (hn : 3 ≤ n) (h : Thm2Stmt n) {ρ : ℝ} (hρ : 0 < ρ) : #(sA (regPoly n ρ)) = ℵ₀ :=
  mk_eq_aleph0 (regPoly_countable hn hρ) (prop1_infinite (h ρ hρ))

/-- **DCG 19, Theorem 2, `s(R_n) = ∞`, for `3 ≤ n ≤ 12`** -/
theorem thm2_s {n : ℕ} (hn : 3 ≤ n) (hn' : n ≤ 12) {ρ : ℝ} (hρ : 0 < ρ) : #(sA (regPoly n ρ)) = ℵ₀ := by
  refine thm2_s_of hn ?_ hρ
  interval_cases n
  · exact Erdos634.Draft.Wk56.thm2_n3
  · exact Erdos634.Draft.Wk56.thm2_n4
  · exact Erdos634.Draft.Wk57E.thm2_n5
  · exact Erdos634.Draft.Wk56.thm2_n6
  · exact Erdos634.Draft.Wk72.thm2_n7
  · exact Erdos634.Draft.Wk56.thm2_n8
  · exact Erdos634.Draft.Wk73.thm2_n9
  · exact Erdos634.Draft.Wk73.thm2_n10
  · exact Erdos634.Draft.Wk73.thm2_n11
  · exact Erdos634.Draft.Wk73.thm2_n12

end Erdos634.Draft.Wk79
