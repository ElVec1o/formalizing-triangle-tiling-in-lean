import Mathlib
import Erdos634.Draft.Wk37L19A
import Erdos634.Draft.LaczFormal23B

/-!
# Wk37L19B: Laczkovich, Combinatorica 10 (1990), Lemma 19, angle level (2026-11-25)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: Miklos Laczkovich (Combinatorica 10 (1990),
Definition 17-18, Lemma 19, p. 293).

`LAng a b c = span_Q {a, b, c}` (Definition 17 for a triangle with angles `a, b, c`), `rAng = dim_Q LAng - 1` (`r_Delta`).
`trdeg_cot_le`: for positive `a, b, c` with `a + b + c = pi`, the real field `Q(cot a, cot b)` has transcendence degree at most `rAng a b c`,
and `rAng a b c <= 2`.  (The printed `F_Delta` is contained in `Q(cot a, cot b)`; that containment, with the geometry, is `Wk37L19C`.)
-/

open Algebra Cardinal Complex

namespace Erdos634.Draft.Wk37L19B

open Erdos634.Laczkovich.L1990A (lcot)
open Erdos634.Draft.Wk37L19A

/-- `L_Delta` (Definition 17 for a triangle with angles `a, b, c`). -/
noncomputable def LAng (a b c : ℝ) : Submodule ℚ ℝ := Submodule.span ℚ ({a, b, c} : Set ℝ)

/-- `r_Delta = dim L_Delta - 1`. -/
noncomputable def rAng (a b c : ℝ) : ℕ := Module.finrank ℚ (LAng a b c) - 1

theorem pi_mem_L {a b c : ℝ} (hs : a + b + c = Real.pi) : Real.pi ∈ LAng a b c := by
  rw [← hs]
  have ha : a ∈ LAng a b c := Submodule.subset_span (by simp)
  have hb : b ∈ LAng a b c := Submodule.subset_span (by simp)
  have hc : c ∈ LAng a b c := Submodule.subset_span (by simp)
  exact add_mem (add_mem ha hb) hc

instance (a b c : ℝ) : Module.Finite ℚ (LAng a b c) :=
  Module.Finite.span_of_finite ℚ (Set.toFinite _)

theorem finrank_L_le (a b c : ℝ) : Module.finrank ℚ (LAng a b c) ≤ 3 := by
  have h := finrank_span_finset_le_card (R := ℚ) ({a, b, c} : Finset ℝ)
  have h2 : (({a, b, c} : Finset ℝ) : Set ℝ).finrank ℚ = Module.finrank ℚ (LAng a b c) := by
    unfold Set.finrank LAng
    rw [show (({a, b, c} : Finset ℝ) : Set ℝ) = ({a, b, c} : Set ℝ) by simp]
  have h3 : ({a, b, c} : Finset ℝ).card ≤ 3 := Finset.card_le_three
  omega

theorem rAng_le_two (a b c : ℝ) : rAng a b c ≤ 2 := by
  unfold rAng; have := finrank_L_le a b c; omega

theorem exp_mem_pm (c : ℤ) :
    Complex.exp (-(c : ℂ) * ((Real.pi : ℂ) * I)) = 1 ∨ Complex.exp (-(c : ℂ) * ((Real.pi : ℂ) * I)) = -1 := by
  have h : Complex.exp (-(c : ℂ) * ((Real.pi : ℂ) * I)) = (-1 : ℂ) ^ (-c) := by
    rw [show -(c : ℂ) = ((-c : ℤ) : ℂ) by push_cast; ring, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  rw [h]
  rcases Int.even_or_odd (-c) with he | ho
  · left; exact he.neg_one_zpow
  · right; exact ho.neg_one_zpow

/-- an integer relation `a u + b v + c pi = 0` becomes `exp(i a alpha) exp(i b beta) = +-1`. -/
theorem exp_rel (α β : ℝ) (a b c : ℤ) (h : (a : ℝ) * α + (b : ℝ) * β + (c : ℝ) * Real.pi = 0) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      Complex.exp ((α : ℂ) * I) ^ a * Complex.exp ((β : ℂ) * I) ^ b = ε := by
  refine ⟨Complex.exp (-(c : ℂ) * ((Real.pi : ℂ) * I)), exp_mem_pm c, ?_⟩
  rw [← Complex.exp_int_mul, ← Complex.exp_int_mul, ← Complex.exp_add]
  congr 1
  have h' : (a : ℂ) * (α : ℂ) + (b : ℂ) * (β : ℂ) + (c : ℂ) * (Real.pi : ℂ) = 0 := by
    exact_mod_cast h
  linear_combination I * h'

/-- from a rational relation to an integer one -/
theorem int_rel (g0 g1 g2 : ℚ) (hg : g0 ≠ 0 ∨ g1 ≠ 0 ∨ g2 ≠ 0) :
    ∃ D : ℕ, 0 < D ∧ ∃ a b c : ℤ, (a : ℚ) = g0 * D ∧ (b : ℚ) = g1 * D ∧ (c : ℚ) = g2 * D := by
  refine ⟨g0.den * g1.den * g2.den, by positivity, g0.num * (g1.den * g2.den), g1.num * (g0.den * g2.den),
    g2.num * (g0.den * g1.den), ?_, ?_, ?_⟩
  · have := Rat.mul_den_eq_num g0
    push_cast
    rw [← this]; ring
  · have := Rat.mul_den_eq_num g1
    push_cast
    rw [← this]; ring
  · have := Rat.mul_den_eq_num g2
    push_cast
    rw [← this]; ring

theorem lcot_mem_E3 (α : ℝ) (hs : Real.sin α ≠ 0) :
    ((lcot α : ℝ) : ℂ) ∈ E3 (Complex.exp ((α : ℂ) * I)) (Complex.exp ((β : ℂ) * I)) := by
  rw [Erdos634.Laczkovich.L23B.cot_complex α hs]
  have hu := u_mem (Complex.exp ((α : ℂ) * I)) (Complex.exp ((β : ℂ) * I))
  exact div_mem (mul_mem (I_mem _ _) (add_mem hu (inv_mem hu))) (sub_mem hu (inv_mem hu))

theorem lcot_mem_E3' (β : ℝ) (α : ℝ) (hs : Real.sin β ≠ 0) :
    ((lcot β : ℝ) : ℂ) ∈ E3 (Complex.exp ((α : ℂ) * I)) (Complex.exp ((β : ℂ) * I)) := by
  rw [Erdos634.Laczkovich.L23B.cot_complex β hs]
  have hv := v_mem (Complex.exp ((α : ℂ) * I)) (Complex.exp ((β : ℂ) * I))
  exact div_mem (mul_mem (I_mem _ _) (add_mem hv (inv_mem hv))) (sub_mem hv (inv_mem hv))

/-- the real field `Q(cot a, cot b)` embeds in `E3`, so its transcendence degree is at most that of `E3`. -/
theorem trdeg_real_le_E3 (α β : ℝ) (hsα : Real.sin α ≠ 0) (hsβ : Real.sin β ≠ 0) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ({lcot α, lcot β} : Set ℝ))
      ≤ Algebra.trdeg ℚ (E3 (Complex.exp ((α : ℂ) * I)) (Complex.exp ((β : ℂ) * I))) := by
  set Er : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ ({lcot α, lcot β} : Set ℝ) with hEr
  let ψ : ℝ →ₐ[ℚ] ℂ := (Complex.ofRealAm).restrictScalars ℚ
  have hle : Er.map ψ ≤ E3 (Complex.exp ((α : ℂ) * I)) (Complex.exp ((β : ℂ) * I)) := by
    rw [hEr, IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
    rintro _ ⟨x, hx, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact lcot_mem_E3 α hsα
    · exact lcot_mem_E3' β α hsβ
  have e1 := AlgEquiv.trdeg_eq (IntermediateField.equivMap Er ψ)
  exact e1.le.trans
    (trdeg_le_of_injective (IntermediateField.inclusion hle) (IntermediateField.inclusion_injective hle))

theorem trdeg_cot_le (α β γ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hs : α + β + γ = Real.pi) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ({lcot α, lcot β} : Set ℝ)) ≤ (rAng α β γ : Cardinal) ∧
      rAng α β γ ≤ 2 := by
  refine ⟨?_, rAng_le_two α β γ⟩
  have hsα : Real.sin α ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hα (by linarith)).ne'
  have hsβ : Real.sin β ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hβ (by linarith)).ne'
  refine (trdeg_real_le_E3 α β hsα hsβ).trans ?_
  set u : ℂ := Complex.exp ((α : ℂ) * I) with hu
  set v : ℂ := Complex.exp ((β : ℂ) * I) with hv
  have hu0 : u ≠ 0 := Complex.exp_ne_zero _
  have hv0 : v ≠ 0 := Complex.exp_ne_zero _
  have hpiL := pi_mem_L hs
  have hd3 := finrank_L_le α β γ
  have haL : α ∈ LAng α β γ := Submodule.subset_span (by simp)
  have hbL : β ∈ LAng α β γ := Submodule.subset_span (by simp)
  have hcases : Module.finrank ℚ (LAng α β γ) = 0 ∨ Module.finrank ℚ (LAng α β γ) = 1 ∨
      Module.finrank ℚ (LAng α β γ) = 2 ∨ Module.finrank ℚ (LAng α β γ) = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · exfalso
    have : LAng α β γ = ⊥ := Submodule.finrank_eq_zero.mp h0
    rw [this] at hpiL
    have : Real.pi = 0 := by simpa using hpiL
    exact Real.pi_pos.ne' this
  · -- d = 1: all rational multiples of pi
    have hr : rAng α β γ = 0 := by unfold rAng; omega
    rw [hr]
    have hpi0 : (⟨Real.pi, hpiL⟩ : LAng α β γ) ≠ 0 := fun h => Real.pi_pos.ne' (congrArg Subtype.val h)
    have hone := (finrank_eq_one_iff_of_nonzero' _ hpi0).mp h1
    obtain ⟨p, hp⟩ := hone ⟨α, haL⟩
    obtain ⟨q, hq⟩ := hone ⟨β, hbL⟩
    have hpα : α = (p : ℝ) * Real.pi := by
      have := congrArg Subtype.val hp
      simp only [Submodule.coe_smul] at this
      rw [← this, Rat.smul_def]
    have hqβ : β = (q : ℝ) * Real.pi := by
      have := congrArg Subtype.val hq
      simp only [Submodule.coe_smul] at this
      rw [← this, Rat.smul_def]
    have key : ∀ (x : ℝ) (r : ℚ), x = (r : ℝ) * Real.pi →
        Complex.exp ((x : ℂ) * I) ^ (2 * r.den) = 1 := by
      intro x r hx
      rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      refine ⟨r.num, ?_⟩
      have hrd : (r : ℝ) * r.den = r.num := by exact_mod_cast Rat.mul_den_eq_num r
      have : ((2 * r.den : ℕ) : ℂ) * ((x : ℂ) * I) = (r.num : ℂ) * (2 * Real.pi * I) := by
        have hxc : (x : ℂ) = (r : ℂ) * Real.pi := by exact_mod_cast hx
        have hrc : (r : ℂ) * r.den = r.num := by exact_mod_cast hrd
        rw [hxc]; push_cast
        linear_combination (2 * (Real.pi : ℂ) * I) * hrc
      exact this
    have := trdeg_le_zero_of_roots u v (2 * p.den) (2 * q.den) (by positivity) (by positivity)
      (Or.inl (key α p hpα)) (Or.inl (key β q hqβ))
    simpa using this
  · -- d = 2
    have hr : rAng α β γ = 1 := by unfold rAng; omega
    rw [hr]
    -- a nontrivial integer relation among alpha, beta, pi
    have hnl : ¬ LinearIndependent ℚ ![α, β, Real.pi] := by
      intro hli
      have hc := linearIndependent_iff_card_eq_finrank_span.mp hli
      have hsub : Submodule.span ℚ (Set.range ![α, β, Real.pi]) ≤ LAng α β γ := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact haL
        · exact hbL
        · exact hpiL
      have := Submodule.finrank_mono hsub
      unfold Set.finrank at hc
      simp only [Fintype.card_fin] at hc
      omega
    obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hnl
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hg
    have hne : g 0 ≠ 0 ∨ g 1 ≠ 0 ∨ g 2 ≠ 0 := by
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr hi)
    obtain ⟨D, hD, a, b, c, ha, hb, hc⟩ := int_rel (g 0) (g 1) (g 2) hne
    have hreal : (a : ℝ) * α + (b : ℝ) * β + (c : ℝ) * Real.pi = 0 := by
      have e0 : (a : ℝ) = (g 0 : ℝ) * D := by exact_mod_cast ha
      have e1 : (b : ℝ) = (g 1 : ℝ) * D := by exact_mod_cast hb
      have e2 : (c : ℝ) = (g 2 : ℝ) * D := by exact_mod_cast hc
      have hg' : (g 0 : ℝ) * α + (g 1 : ℝ) * β + (g 2 : ℝ) * Real.pi = 0 := by
        simpa [Rat.smul_def] using hg
      rw [e0, e1, e2]
      linear_combination (D : ℝ) * hg'
    obtain ⟨ε, hε, hrel⟩ := exp_rel α β a b c hreal
    by_cases hb0 : b = 0
    · have ha0 : a ≠ 0 := by
        intro ha0
        have hc0 : c ≠ 0 := by
          intro hc0
          rcases hne with h | h | h
          · apply h
            have : (a : ℚ) = 0 := by rw [ha0]; simp
            rw [ha] at this
            have hDq : (D : ℚ) ≠ 0 := by positivity
            exact (mul_eq_zero.mp this).resolve_right hDq
          · apply h
            have : (b : ℚ) = 0 := by rw [hb0]; simp
            rw [hb] at this
            have hDq : (D : ℚ) ≠ 0 := by positivity
            exact (mul_eq_zero.mp this).resolve_right hDq
          · apply h
            have : (c : ℚ) = 0 := by rw [hc0]; simp
            rw [hc] at this
            have hDq : (D : ℚ) ≠ 0 := by positivity
            exact (mul_eq_zero.mp this).resolve_right hDq
        have hcpi : (c : ℝ) * Real.pi = 0 := by simpa [ha0, hb0] using hreal
        rcases mul_eq_zero.mp hcpi with h | h
        · exact hc0 (by exact_mod_cast h)
        · exact Real.pi_pos.ne' h
      have := trdeg_le_one_of_rel' u v a b ε hε hu0 hv0 ha0 hrel
      simpa using this
    · have := trdeg_le_one_of_rel u v a b ε hε hu0 hv0 hb0 hrel
      simpa using this
  · have hr : rAng α β γ = 2 := by unfold rAng; omega
    rw [hr]
    simpa using trdeg_le_two u v

end Erdos634.Draft.Wk37L19B

#print axioms Erdos634.Draft.Wk37L19B.trdeg_cot_le
#print axioms Erdos634.Draft.Wk37L19B.rAng_le_two
