import Mathlib
import Erdos634.Draft.Wk44I
import Erdos634.Draft.Wk44J
import Erdos634.Draft.Wk44K
import Erdos634.Draft.LaczFormal1990A

/-!
# Wk44L: the real conjugation of Theorem 14, second half (2026-11-26)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Combinatorica 10 (1990), proof of Theorem 14, second half, p. 292).

Printed: "Let `V` be a vertex of `P` at which `P` has a convex angle `delta`.  Then there are non-negative integers `n, k, m` with `n alpha + k beta + m gamma = delta`. ...  We fix a real number `u < cot delta` such that `u` is
transcendental over `F`.  Let `F-bar` denote the algebraic closure of `F`.  Since `cot alpha` and `u` are both transcendental over `F-bar`, there is an isomorphism `phi` of `C` into itself such that `phi` leaves the elements of `F-bar` fixed
and `phi(cot alpha) = u`.  We show that `phi(cot beta)` and `phi(cot gamma)` are real.  ... This implies that the restriction of `phi` to the field `F(cot alpha, cot beta, cot gamma)` is real."

`exists_conj_part2` (purely algebraic, no tiling): for angles `theta_a, theta_b, theta_c` of a triangle with `cot theta_a` transcendental over a countable real field `F0`, natural numbers `n_a, n_b, n_c` with
`delta = n_a theta_a + n_b theta_b + n_c theta_c in (0, pi)` and `cot delta in F0`, and any real `u` transcendental over `F0`, there are a real subfield `F` containing `F0` and the three cotangents and a ring homomorphism
`phi : F -> R` fixing `F0` pointwise with `phi(cot theta_a) = u`.
Differences to the print: the print eliminates the zero multiplicity (`m = 0`) first; here the three multiplicities are kept and the exponent `k` is `n_b - n_c` (after `w_c = -(w_a w_b)^{-1}`); the case `n_b = n_c` is excluded by
contradiction with the transcendence of `cot theta_a` (print: "`k = 0` ... which is impossible"), inside the proof.  The field `F-bar` is `algebraicClosure (F0c F0) C`; `phi` is built on `K = algebraicClosure (k(cot alpha)) C`
(an algebraic extension of `k(cot alpha)`), by `IsAlgClosed.lift`, then restricted to the real subfield on which it is real-valued (`Wk44J.real_part_hom`).
-/

namespace Erdos634.Draft.Wk44L

open Erdos634.Draft.Wk44H Erdos634.Draft.Wk44I IntermediateField
open Erdos634.Laczkovich.L1990A (lcot)

theorem cot_mem_of_E (L : Subfield ℂ) (hI : Complex.I ∈ L) (θ : ℝ) (hs : Real.sin θ ≠ 0) (hw : E θ ∈ L) :
    ((Real.cos θ / Real.sin θ : ℝ) : ℂ) ∈ L := by
  have hne : E θ ^ 2 - 1 ≠ 0 := by
    intro h0
    have h' : ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * (E θ ^ 2 - 1) = Complex.I * (E θ ^ 2 + 1) := cot_rel θ hs
    have h3 : E θ ^ 2 = 1 := by linear_combination h0
    rw [h0, mul_zero, h3] at h'
    have := congrArg Complex.im h'
    norm_num at this
  have hx : ((Real.cos θ / Real.sin θ : ℝ) : ℂ) = Complex.I * (E θ ^ 2 + 1) / (E θ ^ 2 - 1) := by
    rw [eq_div_iff hne]
    exact cot_rel θ hs
  rw [hx]
  exact L.div_mem (L.mul_mem hI (L.add_mem (L.pow_mem hw 2) L.one_mem)) (L.sub_mem (L.pow_mem hw 2) L.one_mem)

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 3200000 in
theorem exists_conj_part2 (F0 : IntermediateField ℚ ℝ) (θa θb θc : ℝ) (ha : 0 < θa) (hb : 0 < θb) (hc : 0 < θc)
    (hsum : θa + θb + θc = Real.pi) (na nb nc : ℕ)
    (hδ0 : 0 < (na : ℝ) * θa + nb * θb + nc * θc) (hδ1 : (na : ℝ) * θa + nb * θb + nc * θc < Real.pi)
    (hcot : lcot ((na : ℝ) * θa + nb * θb + nc * θc) ∈ F0)
    (hxa : Transcendental F0 (lcot θa)) (u : ℝ) (hu : Transcendental F0 u) :
    ∃ (F : Subfield ℝ) (hF0 : ∀ r ∈ F0, r ∈ F) (hxa' : lcot θa ∈ F) (hxb' : lcot θb ∈ F) (hxc' : lcot θc ∈ F)
      (φ : F →+* ℝ), (∀ (r : ℝ) (hr : r ∈ F0), φ ⟨r, hF0 r hr⟩ = r) ∧ φ ⟨lcot θa, hxa'⟩ = u := by
  classical
  have hπ := Real.pi_pos
  have hsa : Real.sin θa ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ha (by linarith)).ne'
  have hsb : Real.sin θb ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hb (by linarith)).ne'
  have hsc : Real.sin θc ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hc (by linarith)).ne'
  set δ : ℝ := (na : ℝ) * θa + nb * θb + nc * θc with hδ
  have hsδ : Real.sin δ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hδ0 hδ1).ne'
  have hprod : E θa * E θb * E θc = -1 := by
    rw [← E_add, ← E_add, hsum]; exact E_pi
  have hzE : E δ = E θa ^ na * E θb ^ nb * E θc ^ nc := by
    rw [hδ, E_add, E_add, E_nat_mul, E_nat_mul, E_nat_mul]
  -- the tower
  let F0c' := F0c F0
  let k : IntermediateField ↥F0c' ℂ := algebraicClosure F0c' ℂ
  let xa : ℂ := ((lcot θa : ℝ) : ℂ)
  have hxaT : Transcendental ↥k xa := transc_complex F0 _ hxa
  have huT : Transcendental ↥k (u : ℂ) := transc_complex F0 u hu
  obtain ⟨σ0, hσ0c, hσ0g⟩ := exists_base_hom (k := ↥k) xa (u : ℂ) hxaT huT
  let B : IntermediateField ↥k ℂ := k⟮xa⟯
  let K : IntermediateField ↥B ℂ := algebraicClosure ↥B ℂ
  obtain ⟨σ, hσ⟩ := extend_hom (K := ↥K) σ0
  -- memberships
  have hkB : ∀ y : ℂ, y ∈ k → y ∈ B := fun y hy => B.algebraMap_mem (⟨y, hy⟩ : ↥k)
  have hBK : ∀ y : ℂ, y ∈ B → y ∈ K := fun y hy => K.algebraMap_mem (⟨y, hy⟩ : ↥B)
  have hkK : ∀ y : ℂ, y ∈ k → y ∈ K := fun y hy => hBK y (hkB y hy)
  have hIk : Complex.I ∈ k := mem_algebraicClosure_iff.mpr (isAlgebraic_I _)
  have hck : ((lcot δ : ℝ) : ℂ) ∈ k := k.algebraMap_mem (⟨_, mem_F0c hcot⟩ : ↥F0c')
  have hxaB : xa ∈ B := mem_adjoin_simple_self _ xa
  have hz2 : E δ ^ 2 = (((lcot δ : ℝ) : ℂ) + Complex.I) / (((lcot δ : ℝ) : ℂ) - Complex.I) := by
    have h := cot_rel δ hsδ
    have hne : ((lcot δ : ℝ) : ℂ) - Complex.I ≠ 0 := by
      intro h0
      have := congrArg Complex.im h0
      simp at this
    rw [eq_div_iff hne]
    have h' : ((lcot δ : ℝ) : ℂ) * (E δ ^ 2 - 1) = Complex.I * (E δ ^ 2 + 1) := h
    linear_combination h'
  have hzk : E δ ∈ k := by
    have h2 : E δ ^ 2 ∈ k := by
      rw [hz2]; exact k.div_mem (k.add_mem hck hIk) (k.sub_mem hck hIk)
    exact mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow (n := 2) two_pos (mem_algebraicClosure_iff.mp h2))
  have hσk : ∀ (y : ℂ) (hk : y ∈ k) (hK : y ∈ K), σ ⟨y, hK⟩ = y := by
    intro y hk hK
    have e : (⟨y, hK⟩ : ↥K) = algebraMap ↥B ↥K (algebraMap ↥k ↥B ⟨y, hk⟩) := Subtype.ext rfl
    rw [e, hσ, hσ0c]
    rfl
  -- `w_a` is algebraic over `B`
  have hwa2 : E θa ^ 2 = (xa + Complex.I) / (xa - Complex.I) := by
    have h : xa * (E θa ^ 2 - 1) = Complex.I * (E θa ^ 2 + 1) := cot_rel θa hsa
    have hne : xa - Complex.I ≠ 0 := by
      intro h0
      have := congrArg Complex.im h0
      simp [xa] at this
    rw [eq_div_iff hne]
    linear_combination h
  have hIB : Complex.I ∈ B := hkB _ hIk
  have hwa2B : E θa ^ 2 ∈ B := by
    rw [hwa2]; exact B.div_mem (B.add_mem hxaB hIB) (B.sub_mem hxaB hIB)
  have hwaK : E θa ∈ K := by
    apply mem_algebraicClosure_iff.mpr
    refine IsAlgebraic.of_pow (n := 2) two_pos ?_
    exact isAlgebraic_algebraMap (⟨_, hwa2B⟩ : ↥B)
  -- the case `nb = nc` is impossible
  have hnb : nb ≠ nc := by
    intro hbc
    subst hbc
    -- z * w_a^nb = (-1)^nb * w_a^na
    have hrel : E δ * E θa ^ nb = (-1) ^ nb * E θa ^ na := by
      have h1 : (E θa * E θb * E θc) ^ nb = (-1) ^ nb := by rw [hprod]
      calc E δ * E θa ^ nb = E θa ^ na * (E θa * E θb * E θc) ^ nb := by rw [hzE]; ring
        _ = (-1) ^ nb * E θa ^ na := by rw [h1]; ring
    by_cases hna : nb = na
    · subst hna
      have : δ = (nb : ℝ) * Real.pi := by rw [hδ, ← hsum]; ring
      rcases Nat.eq_zero_or_pos nb with h0 | h0
      · subst h0; simp at this; linarith
      · have : (1 : ℝ) ≤ nb := by exact_mod_cast h0
        nlinarith
    · -- w_a is algebraic over k
      have hz0 : E δ ≠ 0 := E_ne_zero δ
      obtain ⟨c2, hc2⟩ : ∃ c2 : ↥k, c2 = (-1) ^ nb := ⟨_, rfl⟩
      let p : Polynomial ↥k := Polynomial.C (⟨E δ, hzk⟩ : ↥k) * Polynomial.X ^ nb - Polynomial.C c2 * Polynomial.X ^ na
      have hp0 : p ≠ 0 := by
        intro h0
        have := congrArg (fun q => Polynomial.coeff q nb) h0
        have h1 : (⟨E δ, hzk⟩ : ↥k) = 0 := by simpa [p, Polynomial.coeff_X_pow, hna] using this
        exact hz0 (congrArg Subtype.val h1)
      have hroot : Polynomial.aeval (E θa) p = 0 := by
        simp only [p, map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_pow]
        have : (algebraMap ↥k ℂ) (⟨E δ, hzk⟩ : ↥k) = E δ := rfl
        rw [this]
        have h2 : (algebraMap ↥k ℂ) c2 = (-1) ^ nb := by rw [hc2]; simp
        rw [h2]
        linear_combination hrel
      have hwak : IsAlgebraic ↥k (E θa) := ⟨p, hp0, hroot⟩
      -- then `cot theta_a` is algebraic over k: contradiction
      have hcl : xa ∈ algebraicClosure (↥k) ℂ := by
        have hwa' : E θa ∈ algebraicClosure (↥k) ℂ := mem_algebraicClosure_iff.mpr hwak
        have hI' : Complex.I ∈ algebraicClosure (↥k) ℂ := (algebraicClosure (↥k) ℂ).algebraMap_mem (⟨_, hIk⟩ : ↥k)
        have hne : E θa ^ 2 - 1 ≠ 0 := by
          intro h0
          have h := cot_rel θa hsa
          have h' : xa * (E θa ^ 2 - 1) = Complex.I * (E θa ^ 2 + 1) := h
          rw [h0, mul_zero] at h'
          have h3 : E θa ^ 2 = 1 := by linear_combination h0
          rw [h3] at h'
          have := congrArg Complex.im h'
          norm_num at this
        have hx : xa = Complex.I * (E θa ^ 2 + 1) / (E θa ^ 2 - 1) := by
          rw [eq_div_iff hne]
          exact cot_rel θa hsa
        rw [hx]
        exact (algebraicClosure (↥k) ℂ).div_mem
          ((algebraicClosure (↥k) ℂ).mul_mem hI' ((algebraicClosure (↥k) ℂ).add_mem
            ((algebraicClosure (↥k) ℂ).pow_mem hwa' 2) (algebraicClosure (↥k) ℂ).one_mem))
          ((algebraicClosure (↥k) ℂ).sub_mem ((algebraicClosure (↥k) ℂ).pow_mem hwa' 2) (algebraicClosure (↥k) ℂ).one_mem)
      exact hxaT (mem_algebraicClosure_iff.mp hcl)
  -- the case `nb ≠ nc`: `w_b` is algebraic over `B`
  have hz0 : E δ ≠ 0 := E_ne_zero δ
  have hrel : E δ * (E θa * E θb) ^ nc = (-1) ^ nc * E θa ^ na * E θb ^ nb := by
    have h1 : (E θa * E θb * E θc) ^ nc = (-1) ^ nc := by rw [hprod]
    calc E δ * (E θa * E θb) ^ nc = E θa ^ na * E θb ^ nb * (E θa * E θb * E θc) ^ nc := by rw [hzE]; ring
      _ = (-1) ^ nc * E θa ^ na * E θb ^ nb := by rw [h1]; ring
  have hIK : Complex.I ∈ K := hkK _ hIk
  have hzK : E δ ∈ K := hkK _ hzk
  have hwbK : E θb ∈ K := by
    have hc1 : E δ * E θa ^ nc ∈ K := K.mul_mem hzK (K.pow_mem hwaK nc)
    have hc2' : (-1 : ℂ) ^ nc * E θa ^ na ∈ K :=
      K.mul_mem (K.pow_mem (K.neg_mem K.one_mem) nc) (K.pow_mem hwaK na)
    let q : Polynomial ↥K := Polynomial.C (⟨E δ * E θa ^ nc, hc1⟩ : ↥K) * Polynomial.X ^ nc
      - Polynomial.C (⟨(-1) ^ nc * E θa ^ na, hc2'⟩ : ↥K) * Polynomial.X ^ nb
    have hq0 : q ≠ 0 := by
      intro h0
      have h1 := congrArg (fun r => Polynomial.coeff r nc) h0
      have h2 : (⟨E δ * E θa ^ nc, hc1⟩ : ↥K) = 0 := by
        simpa [q, Polynomial.coeff_X_pow, Ne.symm hnb] using h1
      have h3 : E δ * E θa ^ nc = 0 := congrArg Subtype.val h2
      exact mul_ne_zero hz0 (pow_ne_zero _ (E_ne_zero θa)) h3
    have hqroot : Polynomial.aeval (E θb) q = 0 := by
      simp only [q, map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_pow]
      show E δ * E θa ^ nc * E θb ^ nc - (-1) ^ nc * E θa ^ na * E θb ^ nb = 0
      linear_combination hrel
    have hbK : IsAlgebraic ↥K (E θb) := ⟨q, hq0, hqroot⟩
    exact mem_algebraicClosure_iff.mpr (hbK.restrictScalars ↥B)
  have hwcK : E θc ∈ K := by
    have h : E θc * (-(E θa * E θb)) = 1 := by linear_combination (-1 : ℂ) * hprod
    rw [eq_inv_of_mul_eq_one_left h]
    exact K.inv_mem (K.neg_mem (K.mul_mem hwaK hwbK))
  have hxaK : xa ∈ K := hBK _ hxaB
  have hxbK := cot_mem_of_E K.toSubfield hIK θb hsb hwbK
  have hxcK := cot_mem_of_E K.toSubfield hIK θc hsc hwcK
  have hσI : σ ⟨Complex.I, hIK⟩ = Complex.I := hσk _ hIk hIK
  have hσz : σ ⟨E δ, hzK⟩ = E δ := hσk _ hzk hzK
  have hσxa : σ ⟨xa, hxaK⟩ = (u : ℂ) := by
    have e : (⟨xa, hxaK⟩ : ↥K) = algebraMap ↥B ↥K (AdjoinSimple.gen ↥k xa) := Subtype.ext rfl
    rw [e, hσ, hσ0g]
  have hmain := Erdos634.Draft.Wk44K.conj_main K.toSubfield σ θa θb θc hsa hsb hsc hprod na nb nc hnb (E δ) hzE
    (norm_E δ) hIK hwaK hwbK hwcK hzK hxaK hxbK hxcK hσI hσz u hσxa
  obtain ⟨F, φ, hmem, hφ⟩ := Erdos634.Draft.Wk44J.real_part_hom K.toSubfield σ
  have hF0K : ∀ r ∈ F0, ((r : ℝ) : ℂ) ∈ K := fun r hr =>
    hkK _ (k.algebraMap_mem (⟨_, mem_F0c hr⟩ : ↥F0c'))
  have hσF0 : ∀ (r : ℝ) (hr : r ∈ F0), σ ⟨((r : ℝ) : ℂ), hF0K r hr⟩ = (r : ℂ) := fun r hr =>
    hσk _ (k.algebraMap_mem (⟨_, mem_F0c hr⟩ : ↥F0c')) _
  have hF0' : ∀ r ∈ F0, r ∈ F := fun r hr => (hmem r).mpr ⟨hF0K r hr, by rw [hσF0 r hr]; simp⟩
  have hxa' : lcot θa ∈ F := (hmem _).mpr ⟨hxaK, by rw [hσxa]; simp⟩
  have hxb' : lcot θb ∈ F := (hmem _).mpr ⟨hxbK, hmain.1⟩
  have hxc' : lcot θc ∈ F := (hmem _).mpr ⟨hxcK, hmain.2⟩
  refine ⟨F, hF0', hxa', hxb', hxc', φ, ?_, ?_⟩
  · intro r hr
    have h := hφ r (hF0K r hr) (hF0' r hr)
    rw [hσF0 r hr] at h
    exact_mod_cast h
  · have h := hφ (lcot θa) hxaK hxa'
    rw [hσxa] at h
    exact_mod_cast h

end Erdos634.Draft.Wk44L

#print axioms Erdos634.Draft.Wk44L.cot_mem_of_E
#print axioms Erdos634.Draft.Wk44L.exists_conj_part2
