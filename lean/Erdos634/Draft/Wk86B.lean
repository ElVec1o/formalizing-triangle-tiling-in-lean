import Mathlib
import Erdos634.Draft.Wk84B1
import Erdos634.Draft.LaczFormal9u

/-!
# Wk86B: closing tasks C2 and C5 of the audit internal notes (2026-11-28)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Michael Beeson (arXiv 1206.1974, Theorems 11.7, 11.11, Lemma 11.16; the proofs of the N-bounds are his, via `Wk84BP_*`,
Apache-2.0); M. Laczkovich (Discrete Math. 140 (1995), Theorem 2.3, the tiling used as witness).

* C2 `gamma2alpha_witness`: there is a `CongruentDissection` with `gamma = 2 alpha`, `alpha` not in `Q pi`, isosceles target with
  base angles `alpha` at `pts 0`, `pts 2`, AND integer tile sides.  Built from `Laczkovich9u.thm23_printed` at `cos alpha = 3/4`
  (no search certificate).  Hence the hypotheses of `Wk84B1.t11_7`, `t11_18`, `l11_16` and of `l11_16_printed` below are
  jointly satisfiable (`witness_applies`).  The number of tiles `N` of the witness is not computed here.
* C5 `l11_16_printed`: Lemma 11.16 with the PRINTED integer-sides hypothesis and NO irrationality hypothesis; irrationality is
  derived (law of cosines gives `cos alpha` rational, `alpha < pi/3`, then Niven).
* Control `irr_needs_lt`: in the Niven step the bound `alpha < pi/3` is needed (`alpha = pi/3` has rational cosine and lies in `Q pi`).
-/

open scoped Classical
open Erdos634.Geometry Erdos634.LaczL35 EuclideanGeometry TriangleTiling

namespace Erdos634.Draft.Wk86B

/-- An angle in `(0, pi/3)` with rational cosine is not a rational multiple of `pi` (Niven). -/
theorem irr_of_rat_cos (α : ℝ) (h0 : 0 < α) (h1 : α < Real.pi / 3) (hq : ∃ q : ℚ, Real.cos α = q) :
    ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi := by
  intro hr
  have hpi := Real.pi_pos
  have hhalf : (1 : ℝ) / 2 < Real.cos α := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) h1
  have hone : Real.cos α < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0 : ℝ)) (by linarith : α ≤ Real.pi) h0
    rwa [Real.cos_zero] at this
  have hmem := niven hr hq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h | h | h | h | h <;> rw [h] at hhalf hone <;> linarith

/-- Control: at `alpha = pi/3` the conclusion of `irr_of_rat_cos` fails although `0 < alpha` and `cos alpha` is rational. -/
theorem irr_needs_lt : 0 < Real.pi / 3 ∧ (∃ q : ℚ, Real.cos (Real.pi / 3) = q) ∧
    ∃ r : ℚ, Real.pi / 3 = (r : ℝ) * Real.pi :=
  ⟨by positivity, ⟨1 / 2, by rw [Real.cos_pi_div_three]; norm_num⟩, ⟨1 / 3, by push_cast; ring⟩⟩

/-- The isosceles triangle with sides `2, 2, 3`, base angles `arccos (3/4)` at the vertices `0` and `2`. -/
theorem iso223 : ∃ T : Tri, ∠ (T.pts 1) (T.pts 0) (T.pts 2) = Real.arccos (3 / 4) ∧
    ∠ (T.pts 1) (T.pts 2) (T.pts 0) = Real.arccos (3 / 4) ∧
    HasAngles T (Real.arccos (3 / 4)) (Real.arccos (3 / 4)) (Real.pi - 2 * Real.arccos (3 / 4)) := by
  obtain ⟨R, ha, hb, hc⟩ := exists_RTri_rat 2 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  set α := Real.arccos (3 / 4) with hα
  have hcos : Real.cos α = 3 / 4 := Real.cos_arccos (by norm_num) (by norm_num)
  have hpi := Real.pi_pos
  have h0 : 0 < α := Real.arccos_pos.2 (by norm_num)
  have h1 : α < Real.pi / 2 := Real.arccos_lt_pi_div_two.2 (by norm_num)
  obtain ⟨r0, r1, r2⟩ := RTri.angles_of R α α h0 h0 (by linarith)
    (by rw [hcos, ha, hb, hc]; norm_num)
    (by rw [hcos, ha, hb, hc]; norm_num)
  have s0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  have s1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
  have s2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
  have t0 : vang (permT R.Δ (Equiv.swap 1 2)) 0 = α := by rw [vang_permT, s0]; exact r0
  have t2 : vang (permT R.Δ (Equiv.swap 1 2)) 2 = α := by rw [vang_permT, s2]; exact r1
  have t1 : vang (permT R.Δ (Equiv.swap 1 2)) 1 = Real.pi - 2 * α := by rw [vang_permT, s1, r2]; ring
  refine ⟨permT R.Δ (Equiv.swap 1 2), t0, ?_, Equiv.swap 1 2, ?_, ?_, ?_⟩
  · rw [ang2]; exact t2
  · rw [s0]; exact t0
  · rw [s1]; exact t2
  · rw [s2]; exact t1

/-- Congruent triangles have the same angles at corresponding vertices. -/
theorem vang_of_congr {T U : Tri} (f : Plane ≃ᵢ Plane) (σ : Equiv.Perm (Fin 3)) (h : ∀ k, f (T.pts k) = U.pts (σ k))
    (k : Fin 3) : vang T k = vang U (σ k) := by
  rw [← vang_permT]
  unfold vang
  have e : ∀ j, (permT U σ).pts j = f (T.pts j) := fun j => (h j).symm
  rw [e, e, e]
  exact (f.toRealAffineIsometryEquiv.toAffineIsometry.angle_map _ _ _).symm

/-- A `(alpha, 2 alpha, pi - 3 alpha)` tiling of an isosceles `(alpha, alpha, pi - 2 alpha)` triangle in the labelling used by
`Wk84B1` (`tile alpha` at model vertex `0`, `gamma` at model vertex `2`, base angles at target vertices `0`, `2`). -/
theorem gamma2alpha_raw : ∃ (N : ℕ) (D : CongruentDissection N),
    tileα D = Real.arccos (3 / 4) ∧ tileγ D = 2 * tileα D ∧
    ∠ (D.target.pts 1) (D.target.pts 0) (D.target.pts 2) = tileα D ∧
    ∠ (D.target.pts 1) (D.target.pts 2) (D.target.pts 0) = tileα D := by
  obtain ⟨T, hA, hC, hT⟩ := iso223
  set α := Real.arccos (3 / 4) with hα
  have hcos : Real.cos α = 3 / 4 := Real.cos_arccos (by norm_num) (by norm_num)
  have hpi := Real.pi_pos
  have h0 : 0 < α := Real.arccos_pos.2 (by norm_num)
  have h1 : α < Real.pi / 3 := by
    by_contra h
    have := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity : (0 : ℝ) ≤ Real.pi / 3)
      (Real.arccos_le_pi (3 / 4)) (not_lt.mp h)
    rw [Real.cos_pi_div_three, hcos] at this; norm_num at this
  obtain ⟨Δ', d0, d1, -, N, D, hcar, hcon⟩ :=
    Erdos634.Laczkovich9u.thm23_printed α h0 h1 ⟨3 / 4, by rw [hcos]; norm_num⟩ T hT
  let D1 : CongruentDissection N :=
    { target := T, tile := D.tile, covers := by rw [← hcar]; exact D.covers,
      interiors_disjoint := D.interiors_disjoint, model := D.model, tiles_congruent := D.tiles_congruent }
  obtain ⟨f, σ, hf⟩ := hcon
  let τ : Equiv.Perm (Fin 3) := (Equiv.swap 1 2).trans σ.symm
  have στ : ∀ k, σ (τ k) = Equiv.swap (1 : Fin 3) 2 k := fun k => by simp [τ]
  have hm : ∀ k, vang (D1.relabelModel τ).model k = vang Δ' (Equiv.swap (1 : Fin 3) 2 k) := by
    intro k
    have : vang (D1.relabelModel τ).model k = vang D.model (τ k) := by
      have e : (D1.relabelModel τ).model = (permT D.model τ) := rfl
      rw [e, vang_permT]
    rw [this, vang_of_congr f σ hf, στ]
  have ea : tileα (D1.relabelModel τ) = α := by
    show vang (D1.relabelModel τ).model 0 = α
    rw [hm, show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide]; exact d0
  have eg : tileγ (D1.relabelModel τ) = 2 * α := by
    show ∠ ((D1.relabelModel τ).model.pts 0) ((D1.relabelModel τ).model.pts 2) ((D1.relabelModel τ).model.pts 1) = 2 * α
    have : vang (D1.relabelModel τ).model 2 = 2 * α := by
      rw [hm, show Equiv.swap (1 : Fin 3) 2 2 = 1 by decide]; exact d1
    exact this
  refine ⟨N, D1.relabelModel τ, ea, by rw [eg, ea], ?_, ?_⟩
  · rw [ea]; exact hA
  · rw [ea]; exact hC

/-- **C2.** The hypotheses of M. Beeson's `gamma = 2 alpha` theorems (and the printed integer-sides hypothesis) are jointly
satisfiable by a real `CongruentDissection`. -/
theorem gamma2alpha_witness : ∃ (N : ℕ) (D : CongruentDissection N) (a b c : ℕ),
    dist (D.model.pts 1) (D.model.pts 2) = a ∧ dist (D.model.pts 2) (D.model.pts 0) = b ∧
    dist (D.model.pts 0) (D.model.pts 1) = c ∧
    tileγ D = 2 * tileα D ∧ (¬ ∃ r : ℚ, tileα D = (r : ℝ) * Real.pi) ∧
    ∠ (D.target.pts 1) (D.target.pts 0) (D.target.pts 2) = tileα D ∧
    ∠ (D.target.pts 1) (D.target.pts 2) (D.target.pts 0) = tileα D := by
  obtain ⟨N, D, ea, hγ, hA, hC⟩ := gamma2alpha_raw
  have hcos : Real.cos (Real.arccos (3 / 4)) = 3 / 4 := Real.cos_arccos (by norm_num) (by norm_num)
  have h0 : 0 < Real.arccos (3 / 4) := Real.arccos_pos.2 (by norm_num)
  have h1 : Real.arccos (3 / 4) < Real.pi / 3 := by
    by_contra h
    have := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity : (0 : ℝ) ≤ Real.pi / 3)
      (Real.arccos_le_pi (3 / 4)) (not_lt.mp h)
    rw [Real.cos_pi_div_three, hcos] at this; norm_num at this
  have hirr : ¬ ∃ r : ℚ, tileα D = (r : ℝ) * Real.pi := by
    rw [ea]; exact irr_of_rat_cos _ h0 h1 ⟨3 / 4, by rw [hcos]; norm_num⟩
  obtain ⟨κ, hκ, a, b, c, ha, hb, hc, -⟩ := exists_int_scale D hγ hirr hA hC
  obtain ⟨h1', h2', h3', h4'⟩ := scale_hyps D hκ hγ hirr hA hC
  exact ⟨N, CongruentDissection.scale D κ hκ, a, b, c, ha, hb, hc, h1', h2', h3', h4'⟩

/-- One statement with the object, all hypotheses of Theorems 11.7, 11.11 and the corollary, and their conclusions. -/
theorem witness_applies : ∃ (N : ℕ) (D : CongruentDissection N),
    (tileγ D = 2 * tileα D ∧ (¬ ∃ r : ℚ, tileα D = (r : ℝ) * Real.pi) ∧
      ∠ (D.target.pts 1) (D.target.pts 0) (D.target.pts 2) = tileα D ∧
      ∠ (D.target.pts 1) (D.target.pts 2) (D.target.pts 0) = tileα D) ∧
    ¬ Squarefree N ∧ 45 ≤ N ∧ N ≠ 20 := by
  obtain ⟨N, D, -, -, -, -, -, -, hγ, hirr, hA, hC⟩ := gamma2alpha_witness
  exact ⟨N, D, ⟨hγ, hirr, hA, hC⟩, Erdos634.Draft.Wk84B1.t11_7 D hγ hirr hA hC,
    Erdos634.Draft.Wk84B1.t11_18 D hγ hirr hA hC, Erdos634.Draft.Wk84B1.l11_16 D hγ hirr hA hC⟩

/-- With integer tile sides and `gamma = 2 alpha`, `alpha` is not a rational multiple of `pi`. -/
theorem irr_of_int_sides {N : ℕ} (D : CongruentDissection N) {a b c : ℕ}
    (ha : dist (D.model.pts 1) (D.model.pts 2) = a) (hb : dist (D.model.pts 2) (D.model.pts 0) = b)
    (hc : dist (D.model.pts 0) (D.model.pts 1) = c) (hγ : tileγ D = 2 * tileα D) :
    ¬ ∃ r : ℚ, tileα D = (r : ℝ) * Real.pi := by
  have ne : ∀ x y : Fin 3, x ≠ y → D.model.pts x ≠ D.model.pts y := fun x y h hh => h (D.model.indep.injective hh)
  have ea : tileα D = vang D.model 0 := rfl
  have eg : tileγ D = vang D.model 2 := rfl
  have hsum := vang_sum D.model
  have nc : ∀ i : Fin 3, 0 < vang D.model i := by
    intro i
    have hnc : ¬ Collinear ℝ ({D.model.pts (i + 1), D.model.pts i, D.model.pts (i + 2)} : Set Plane) := by
      have h := affineIndependent_iff_not_collinear.mp D.model.indep
      have hr : Set.range D.model.pts = {D.model.pts (i + 1), D.model.pts i, D.model.pts (i + 2)} := by
        ext x
        constructor
        · rintro ⟨k, rfl⟩
          have : k = i + 1 ∨ k = i ∨ k = i + 2 := by revert i k; decide
          rcases this with h | h | h <;> rw [h] <;> simp
        · intro hx
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
          rcases hx with h | h | h <;> exact ⟨_, h.symm⟩
      rwa [hr] at h
    exact angle_pos_of_not_collinear hnc
  have hα0 : 0 < tileα D := ea ▸ nc 0
  have hα1 : tileα D < Real.pi / 3 := by
    have := nc 1
    rw [← eg, hγ, ← ea] at hsum
    linarith
  have hbp : (0 : ℝ) < b := by rw [← hb]; exact dist_pos.2 (ne 2 0 (by decide))
  have hcp : (0 : ℝ) < c := by rw [← hc]; exact dist_pos.2 (ne 0 1 (by decide))
  have hlaw := EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
    (D.model.pts 1) (D.model.pts 0) (D.model.pts 2)
  have hang : ∠ (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = tileα D := rfl
  rw [hang, dist_comm (D.model.pts 1) (D.model.pts 0), ha, hc, hb] at hlaw
  refine irr_of_rat_cos _ hα0 hα1 ⟨((b : ℚ) ^ 2 + (c : ℚ) ^ 2 - (a : ℚ) ^ 2) / (2 * b * c), ?_⟩
  push_cast
  rw [eq_div_iff (by positivity)]
  linear_combination hlaw

/-- **C5. Lemma 11.16 as printed** (integer tile sides; no irrationality hypothesis): `N <> 20`. -/
theorem l11_16_printed {N : ℕ} (D : CongruentDissection N) {a b c : ℕ}
    (ha : dist (D.model.pts 1) (D.model.pts 2) = a) (hb : dist (D.model.pts 2) (D.model.pts 0) = b)
    (hc : dist (D.model.pts 0) (D.model.pts 1) = c) (hγ : tileγ D = 2 * tileα D)
    (hA : ∠ (D.target.pts 1) (D.target.pts 0) (D.target.pts 2) = tileα D)
    (hC : ∠ (D.target.pts 1) (D.target.pts 2) (D.target.pts 0) = tileα D) : N ≠ 20 :=
  Erdos634.Draft.Wk84B1.l11_16 D hγ (irr_of_int_sides D ha hb hc hγ) hA hC

/-- All hypotheses of `l11_16_printed` hold together on one object, and the conclusion is obtained for it. -/
theorem l11_16_printed_witness : ∃ (N : ℕ) (D : CongruentDissection N) (a b c : ℕ),
    (dist (D.model.pts 1) (D.model.pts 2) = a ∧ dist (D.model.pts 2) (D.model.pts 0) = b ∧
      dist (D.model.pts 0) (D.model.pts 1) = c ∧ tileγ D = 2 * tileα D ∧
      ∠ (D.target.pts 1) (D.target.pts 0) (D.target.pts 2) = tileα D ∧
      ∠ (D.target.pts 1) (D.target.pts 2) (D.target.pts 0) = tileα D) ∧ N ≠ 20 := by
  obtain ⟨N, D, a, b, c, ha, hb, hc, hγ, -, hA, hC⟩ := gamma2alpha_witness
  exact ⟨N, D, a, b, c, ⟨ha, hb, hc, hγ, hA, hC⟩, l11_16_printed D ha hb hc hγ hA hC⟩

end Erdos634.Draft.Wk86B

#print axioms Erdos634.Draft.Wk86B.gamma2alpha_witness
#print axioms Erdos634.Draft.Wk86B.witness_applies
#print axioms Erdos634.Draft.Wk86B.l11_16_printed
#print axioms Erdos634.Draft.Wk86B.l11_16_printed_witness
#print axioms Erdos634.Draft.Wk86B.irr_needs_lt
