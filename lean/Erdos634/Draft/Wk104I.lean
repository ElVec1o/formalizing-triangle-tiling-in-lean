import Erdos634.Draft.Wk104G

/-!
# Wk104I: the PRINTED counts: `R_7` is 21 and `R_8` is 24 similar symmetric trapezoids, 2026-12-01

NOTE, UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Theorem 2, p. 414: "This proves that `R_7` can be decomposed into 21
similar symmetric trapezoids.  The same construction shows (using `α = 2π/8` instead of `2π/7`) that `R_8` can be decomposed into 24 similar symmetric
trapezoids."  Both counts are proved here with the print's construction: three links of the SAME shape `T(x)`, `x > 0` a root given by the
intermediate value theorem.  (For `n = 8` the root is `x = 0.114494...`, a root of a cubic over `Q(√2)`; it is not in `Q(√2)`, which is why the earlier
`Z[√2]` certificate used another chain with 56 pieces.)
-/

namespace Erdos634.Draft.Wk104

open scoped Classical Pointwise
open Filter Topology
open Erdos634.Geometry Erdos634.Draft.Wk38 Erdos634.Draft.Wk56

/-- `R_n` is the union of exactly `N` pairwise similar symmetric trapezoids with disjoint interiors -/
def DecExactly (S : Set Plane) (N : ℕ) : Prop :=
  ∃ (c b h : ℝ) (F : Finset (Set Plane)), 0 < h ∧ 0 < b ∧ 0 < b - 2 * h * c ∧ F.card = N ∧ (∀ T ∈ F, SimTrap c b h T ∧ (interior T).Nonempty) ∧
    ⋃₀ (F : Set (Set Plane)) = S ∧ ∀ T ∈ F, ∀ T' ∈ F, T ≠ T' → Disjoint (interior T) (interior T')

/-- a chain whose links all have the shape `x` gives exactly `n (K+1)` similar trapezoids -/
theorem exact_of_chain (n : ℕ) [NeZero n] (hn : 5 ≤ n) {a b e y : ℕ → ℝ} {K : ℕ} (H : Chain n a b e y K) {x : ℝ} (hx : 0 < x)
    (hy : ∀ i ≤ K, y i = x * a i) : DecExactly (regPoly n (rad n b e K)) ((K + 1) * n) := by
  have hc := co_pos n hn
  have hs := si_pos n hn
  obtain ⟨hU, hD, hI⟩ := chain_tiles n hn H
  set Pc : Fin (K + 1) × Fin n → Set Plane := fun p => piece n a b y p.1.val p.2 with hPc
  have inj : Function.Injective Pc := by
    intro p q h
    by_contra hne
    have hd := hD p q hne
    have e : piece n a b y p.1.val p.2 = piece n a b y q.1.val q.2 := h
    rw [← e] at hd
    obtain ⟨z, hz⟩ := hI p
    exact Set.disjoint_left.mp hd hz hz
  have hsim : ∀ p, SimTrap (co n / si n) (x + 2 * co n) (si n) (Pc p) := by
    intro p
    have hiK : p.1.val ≤ K := Nat.lt_succ_iff.mp p.1.isLt
    have ha := H.apos _ hiK
    refine ⟨Nv n a b p.1.val (p.2 + 1), Dv n p.2, Pv n p.2, a p.1.val, ha, norm_Dv n p.2, norm_Pv n p.2, inner_DP n p.2, ?_⟩
    show piece n a b y p.1.val p.2 = _
    unfold piece
    rw [hy _ hiK]
    congr 2
    ring
  refine ⟨co n / si n, x + 2 * co n, si n, Finset.univ.image Pc, hs, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · have : si n * (co n / si n) = co n := by have := hs.ne'; field_simp
    rw [mul_assoc, this]; linarith
  · rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  · intro T hT
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hT
    exact ⟨hsim p, hI p⟩
  · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.sUnion_range]
    exact hU
  · intro T hT T' hT' hne
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hT'
    exact hD p q (fun h => hne (by rw [h]))

theorem DecExactly_smul {S : Set Plane} {N : ℕ} (h : DecExactly S N) {s : ℝ} (hs : 0 < s) : DecExactly (s • S) N := by
  obtain ⟨c, b, h0, F, hh, hb, ht, hN, hF, hU, hD⟩ := h
  have inj : Function.Injective (fun T : Set Plane => s • T) := fun A B hAB => by
    have := congrArg (fun T : Set Plane => s⁻¹ • T) hAB
    simpa only [inv_smul_smul₀ hs.ne'] using this
  refine ⟨c, b, h0, F.image (fun T => s • T), hh, hb, ht, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ inj, hN]
  · intro T hT
    obtain ⟨T0, hT0, rfl⟩ := Finset.mem_image.mp hT
    refine ⟨SimTrap_smul hs (hF T0 hT0).1, ?_⟩
    rw [interior_smul₀ hs.ne']
    exact (hF T0 hT0).2.smul_set
  · rw [← hU, Finset.coe_image, Set.smul_set_sUnion, Set.sUnion_image]
  · intro T hT T' hT' hne
    obtain ⟨T0, hT0, rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨T1, hT1, rfl⟩ := Finset.mem_image.mp hT'
    have hdis := hD T0 hT0 T1 hT1 (fun h => hne (by rw [h]))
    rw [interior_smul₀ hs.ne', interior_smul₀ hs.ne', Set.disjoint_left]
    rintro z ⟨p, hp, rfl⟩ ⟨q, hq, hpq⟩
    have : q = p := smul_right_injective Plane hs.ne' hpq
    subst this
    exact Set.disjoint_left.mp hdis hp hq

/-- three links of one shape: needs only `1/2 < co n` and `g_3 < 0` -/
theorem thm2_three (n : ℕ) (hn : 5 ≤ n) (hc2 : 1 / 2 < co n) (hg : gq (co n) 3 < 0) :
    ∀ ρ : ℝ, 0 < ρ → DecExactly (regPoly n ρ) (3 * n) := by
  have : NeZero n := ⟨by omega⟩
  set c := co n with hc
  -- the shape: a root of `a_3 (x) = 0`
  have cont : Continuous (fun x : ℝ => (st c (fun _ => x) 3).1) := by
    simp only [st]; fun_prop
  have f0 : (st c (fun _ => (0:ℝ)) 3).1 < 0 := hg
  have big : ∀ᶠ T : ℝ in atTop, 0 < (st c (fun _ => T) 3).1 ∧ 0 < T := by
    refine Filter.Eventually.and ?_ (eventually_gt_atTop 0)
    filter_upwards [(st_large c 3).1.eventually (lt_mem_nhds one_pos), eventually_gt_atTop 0] with T h1 h2
    have := mul_pos h1 (pow_pos h2 3)
    rwa [div_mul_cancel₀ _ (pow_pos h2 3).ne'] at this
  obtain ⟨X, hX, hX0⟩ := big.exists
  obtain ⟨x, hx, hroot⟩ := intermediate_value_Icc hX0.le cont.continuousOn ⟨f0.le, hX.le⟩
  simp only at hroot
  have xpos : 0 < x := by
    refine lt_of_le_of_ne hx.1 (fun h => ?_)
    rw [← h] at hroot
    linarith
  set a := fun i => (st c (fun _ => x) i).1 with ha
  set b := fun i => (st c (fun _ => x) i).2.1 with hb
  set e := fun i => (st c (fun _ => x) i).2.2 with he
  have a0 : a 0 = 1 := rfl
  have a1 : a 1 = x + 2 * c - 1 := by simp [ha, st]
  have a2 : a 2 = x ^ 2 + (4 * c - 2) * x + (4 * c ^ 2 - 2 * c) := by simp [ha, st]; ring
  have apos : ∀ i ≤ 2, 0 < a i := by
    intro i hi
    interval_cases i
    · rw [a0]; exact one_pos
    · rw [a1]; linarith
    · rw [a2]
      have h1 : 0 < x ^ 2 := pow_pos xpos 2
      have h2 : 0 < (4 * c - 2) * x := mul_pos (by linarith) xpos
      have h3 : 0 < 4 * c ^ 2 - 2 * c := by nlinarith
      linarith
  have H : Chain n a b e (fun i => x * a i) 2 :=
    { a0 := rfl
      b0 := rfl
      e0 := rfl
      ra := fun i _ => by simp only [ha, he, st, ← hc]
      rb := fun i _ => by simp only [ha, hb, st]
      re := fun i _ => by simp only [ha, hb, he, st]
      apos := apos
      ypos := fun i hi => mul_pos xpos (apos i hi)
      close := hroot }
  have dec := exact_of_chain n hn H xpos (fun i _ => rfl)
  intro ρ hρ
  have hrad := rad_pos n hn H
  have h := DecExactly_smul dec (div_pos hρ hrad)
  rwa [regPoly_scale n (div_pos hρ hrad), div_mul_cancel₀ _ hrad.ne'] at h

/-- the first three greedy terms in closed form -/
theorem gq3 (c : ℝ) : gq c 3 = 8 * c ^ 3 - 4 * c ^ 2 - 1 := by
  simp [gq, st]; ring

/-- **The print's `R_7`: 21 similar symmetric trapezoids.** -/
theorem thm2_n7_21 : ∀ ρ : ℝ, 0 < ρ → DecExactly (regPoly 7 ρ) 21 := by
  have : NeZero 7 := ⟨by norm_num⟩
  have hg : gq (co 7) 3 < 0 ∧ 1 / 2 < co 7 := by
    have h := cos_encl 7 (by norm_num) 623489801858733530525004884004 6 (by norm_num) (by decide +kernel) (by decide +kernel)
      0.5521 (1 - (3.1416 / 7) ^ 2 / 2)
      (by
        have := Real.pi_gt_d4
        refine cos_up_big ?_ ?_
        · rw [le_div_iff₀ (by norm_num)]; push_cast; linarith
        · rw [div_le_iff₀ (by norm_num)]; push_cast; linarith [Real.pi_pos])
      (by
        have := Real.pi_lt_d4
        refine cos_low (by positivity) ?_
        push_cast
        linarith [div_le_div_of_nonneg_right this.le (show (0:ℝ) ≤ 7 by norm_num)])
      (by norm_num [Sc]) (by norm_num [Sc])
    have e : co 7 = Real.cos (2 * Real.pi / (7:ℕ)) := rfl
    rw [← e] at h
    have l : (0.62:ℝ) ≤ co 7 := le_trans (by norm_num [Sc]) h.1
    have u : co 7 ≤ 0.63 := le_trans h.2 (by norm_num [Sc])
    refine ⟨?_, by linarith [l]⟩
    rw [gq3]
    have h3 : co 7 ^ 3 ≤ 0.63 ^ 3 := pow_le_pow_left₀ (by linarith) u 3
    have h2 : (0.62:ℝ) ^ 2 ≤ co 7 ^ 2 := pow_le_pow_left₀ (by norm_num) l 2
    norm_num at h2 h3
    linarith
  exact thm2_three 7 (by norm_num) hg.2 hg.1

/-- **The print's `R_8`: 24 similar symmetric trapezoids.** -/
theorem thm2_n8_24 : ∀ ρ : ℝ, 0 < ρ → DecExactly (regPoly 8 ρ) 24 := by
  have : NeZero 8 := ⟨by norm_num⟩
  have e : co 8 = Real.sqrt 2 / 2 := by
    unfold co al
    rw [show 2 * Real.pi / ((8:ℕ):ℝ) = Real.pi / 4 by push_cast; ring, Real.cos_pi_div_four]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have l : (1.41:ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have u : Real.sqrt 2 < 1.42 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine thm2_three 8 (by norm_num) (by rw [e]; linarith) ?_
  rw [gq3, e]
  have h3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    rw [pow_succ, h2]
  have : 8 * (Real.sqrt 2 / 2) ^ 3 - 4 * (Real.sqrt 2 / 2) ^ 2 - 1 = 2 * Real.sqrt 2 - 3 := by
    linear_combination h3 - h2
  rw [this]; linarith

end Erdos634.Draft.Wk104
