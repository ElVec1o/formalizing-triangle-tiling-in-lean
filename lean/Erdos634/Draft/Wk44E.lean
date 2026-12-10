import Mathlib
import Erdos634.Draft.Wk44D

/-!
# Wk44E: the real conjugation of Theorem 14, part 1 (2026-11-26)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Combinatorica 10 (1990), proof of Theorem 14, first half, p. 292).

Printed (first half of the proof of Theorem 14): "Assume that `cot beta` is transcendental over `F`; then `cot beta` is transcendental over `F_1 = F(cot alpha)` as well.  Let `U` denote the set of those real numbers which are
transcendental over `F_1` and let `u in U` be arbitrary.  Then there exists an isomorphism `phi : F_1(cot beta) -> R` such that `phi` leaves the elements of `F_1` fixed and `phi(cot beta) = u`.  Since `gamma = pi - alpha - beta`, `cot gamma =
(1 - cot alpha cot beta)/(cot alpha + cot beta)` ... Since `U` is everywhere dense in `R`, we can choose `u` in such a way that `u` and `(1 - cot alpha . u)/(cot alpha + u)` are both negative."

`exists_conj_part1` is exactly this, purely algebraic (no geometry): for `F0` countable, `x` algebraic over `F0`, `y` transcendental over `F0` and `z = (1 - x y)/(x + y)` (with `x + y > 0`), there is a subfield `F` of `R`
containing `F0, x, y, z` and a ring homomorphism `phi : F -> R` fixing `F0` pointwise such that no two of `phi x, phi y, phi z` are both positive.
(The print asks for `u` and `w` both negative; what Theorem 5 needs, and what is proved, is the weaker conclusion "at most one of the three images is positive", obtained with `u < -(|x| + 1)`: if `x > 0` then `u < -x`, so `x + u < 0`,
`1 - x u > 0`, `w < 0`; if `x <= 0` then `x` and `u` are not positive.)
-/

namespace Erdos634.Draft.Wk44E

open IntermediateField

set_option synthInstance.maxHeartbeats 400000 in
theorem exists_conj_part1 (F0 : IntermediateField ℚ ℝ) [Countable F0] (x y z : ℝ)
    (hz : z = (1 - x * y) / (x + y)) (hx : IsAlgebraic F0 x) (hy : Transcendental F0 y) :
    ∃ (F : Subfield ℝ) (hF0 : ∀ r ∈ F0, r ∈ F) (hxF : x ∈ F) (hyF : y ∈ F) (hzF : z ∈ F) (φ : F →+* ℝ),
      (∀ (r : ℝ) (hr : r ∈ F0), φ ⟨r, hF0 r hr⟩ = r) ∧
      ¬ (0 < φ ⟨x, hxF⟩ ∧ 0 < φ ⟨y, hyF⟩) ∧ ¬ (0 < φ ⟨x, hxF⟩ ∧ 0 < φ ⟨z, hzF⟩) ∧ ¬ (0 < φ ⟨y, hyF⟩ ∧ 0 < φ ⟨z, hzF⟩) := by
  classical
  let F1 : IntermediateField F0 ℝ := F0⟮x⟯
  haveI : Algebra.IsAlgebraic F0 F1 := IntermediateField.isAlgebraic_adjoin_simple hx.isIntegral
  have hyF1 : Transcendental F1 y := fun h => hy (h.restrictScalars F0)
  obtain ⟨u, hu, hut⟩ := Erdos634.Draft.Wk44D.exists_transc_Ioo F0 x hx (-(|x| + 2)) (-(|x| + 1)) (by linarith)
  have hu1 : u < -(|x| + 1) := hu.2
  have hxabs : x ≤ |x| := le_abs_self x
  let K : IntermediateField F1 ℝ := F1⟮y⟯
  let ey := RatFunc.algEquivOfTranscendental y hyF1
  let eu := RatFunc.algEquivOfTranscendental u hut
  let ψ : K →ₐ[F1] ℝ := (IntermediateField.val F1⟮u⟯).comp ((eu : RatFunc F1 →ₐ[F1] F1⟮u⟯).comp (ey.symm : K →ₐ[F1] RatFunc F1))
  have hψy : ψ (IntermediateField.AdjoinSimple.gen F1 y) = u := by
    show ((eu (ey.symm (IntermediateField.AdjoinSimple.gen F1 y))) : ℝ) = u
    rw [RatFunc.algEquivOfTranscendental_symm_gen]
    exact RatFunc.algEquivOfTranscendental_X u hut
  -- elements of F1 are fixed
  have hfix : ∀ (r : ℝ) (hr1 : r ∈ F1) (hK : r ∈ K), ψ ⟨r, hK⟩ = r := by
    intro r hr1 hK
    have := ψ.commutes ⟨r, hr1⟩
    exact this
  have hxF1 : x ∈ F1 := IntermediateField.mem_adjoin_simple_self F0 x
  have hxK : x ∈ K := K.algebraMap_mem ⟨x, hxF1⟩
  have hyK : y ∈ K := IntermediateField.mem_adjoin_simple_self F1 y
  have hzK : z ∈ K := by
    rw [hz]
    exact K.div_mem (K.sub_mem K.one_mem (K.mul_mem hxK hyK)) (K.add_mem hxK hyK)
  have hF0K : ∀ r ∈ F0, r ∈ K := by
    intro r hr
    have h1 : r ∈ F1 := F1.algebraMap_mem ⟨r, hr⟩
    exact K.algebraMap_mem ⟨r, h1⟩
  have hφx : ψ ⟨x, hxK⟩ = x := hfix x hxF1 hxK
  have hφy : ψ ⟨y, hyK⟩ = u := by
    have : (⟨y, hyK⟩ : K) = IntermediateField.AdjoinSimple.gen F1 y := rfl
    rw [this]; exact hψy
  have hφz : ψ ⟨z, hzK⟩ = (1 - x * u) / (x + u) := by
    have : (⟨z, hzK⟩ : K) = (1 - ⟨x, hxK⟩ * ⟨y, hyK⟩) / (⟨x, hxK⟩ + ⟨y, hyK⟩) := by
      apply Subtype.ext
      simp [hz]
    rw [this, map_div₀, map_sub, map_mul, map_add, map_one, hφx, hφy]
  have hu0 : u < 0 := by linarith [abs_nonneg x]
  have hw : 0 < x → ψ ⟨z, hzK⟩ < 0 := by
    intro hxpos
    rw [hφz]
    have h1 : x + u < 0 := by rw [abs_of_pos hxpos] at hu1; linarith
    have h2 : 0 < 1 - x * u := by nlinarith
    exact div_neg_of_pos_of_neg h2 h1
  have f1 : ¬ (0 < ψ ⟨x, hxK⟩ ∧ 0 < ψ ⟨y, hyK⟩) := by
    rw [hφx, hφy]; intro h; linarith [h.2]
  have f2 : ¬ (0 < ψ ⟨x, hxK⟩ ∧ 0 < ψ ⟨z, hzK⟩) := by
    rw [hφx]; intro h; linarith [hw h.1, h.2]
  have f3 : ¬ (0 < ψ ⟨y, hyK⟩ ∧ 0 < ψ ⟨z, hzK⟩) := by
    rw [hφy]; intro h; linarith [h.1]
  exact ⟨K.toSubfield, hF0K, hxK, hyK, hzK, ψ.toRingHom, fun r hr => hfix r (F1.algebraMap_mem ⟨r, hr⟩) (hF0K r hr), f1, f2, f3⟩

end Erdos634.Draft.Wk44E

#print axioms Erdos634.Draft.Wk44E.exists_conj_part1
