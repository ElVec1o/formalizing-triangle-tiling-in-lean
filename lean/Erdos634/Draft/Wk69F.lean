import Mathlib
import Erdos634.Draft.Wk69D
import Erdos634.Draft.Wk69E

/-!
# Wk69F: infinitely many pairwise different shapes of rational triangles with a given angle `delta` (item 15c, atom R10.4b)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, p. 337: "infinitely many triples (alpha, beta, delta) with commensurable sines, from rational points of the ellipse
x^2 + d y^2 = 1"), Beeson, Beeson-Zhang.

From the rational side data of `Wk69E` (`(a, b, c) = (tF n, bF n, 1)`, `b^2 = 1 + a^2 - 2 rc a`) build rational triangles `Rfam rc n` with `cos (vang Delta 1) = rc`
(`cos_vang1_fam`), compute the sum of the three angle cosines `rc + (1 + a)(1 - rc)/b` (`cosSum_fam`), which separates the shapes (`shapeOf_inj`).
`exists_family`: for `-1 < rc < 1` there are rational triangles `R n` with `cos (vang (R n).Delta 1) = rc` and pairwise different `shapeOf`.
-/

namespace Erdos634.Draft.Wk69

open Erdos634.Geometry Erdos634.LaczL22 Erdos634.LaczL35 Erdos634.TilePlacement

variable {rc : ℚ}

theorem Rfam_ex (h1 : -1 < rc) (h2 : rc < 1) (n : ℕ) : ∃ R : RTri, R.a = tF rc n ∧ R.b = bF rc n ∧ R.c = 1 := by
  obtain ⟨a, b, c⟩ := tri_ineq h1 h2 n
  exact exists_RTri_rat (tF rc n) (bF rc n) 1 (tF_pos h1 h2 n) (bF_pos h1 h2 n) one_pos (by linarith) (by linarith) (by linarith)

noncomputable def Rfam (h1 : -1 < rc) (h2 : rc < 1) (n : ℕ) : RTri := Classical.choose (Rfam_ex h1 h2 n)

theorem Rfam_spec (h1 : -1 < rc) (h2 : rc < 1) (n : ℕ) :
    (Rfam h1 h2 n).a = tF rc n ∧ (Rfam h1 h2 n).b = bF rc n ∧ (Rfam h1 h2 n).c = 1 := Classical.choose_spec (Rfam_ex h1 h2 n)

theorem fam_real (h1 : -1 < rc) (h2 : rc < 1) (n : ℕ) :
    ((Rfam h1 h2 n).a : ℝ) = (tF rc n : ℝ) ∧ ((Rfam h1 h2 n).b : ℝ) = (bF rc n : ℝ) ∧ ((Rfam h1 h2 n).c : ℝ) = 1 := by
  obtain ⟨a, b, c⟩ := Rfam_spec h1 h2 n
  refine ⟨by rw [a], by rw [b], by rw [c]; simp⟩

theorem bF_sq_real (h1 : -1 < rc) (h2 : rc < 1) (n : ℕ) :
    (bF rc n : ℝ) ^ 2 = 1 + (tF rc n : ℝ) ^ 2 - 2 * (rc : ℝ) * (tF rc n : ℝ) := by
  exact_mod_cast bF_sq h1 h2 n

theorem cos_vang1_fam (h1 : -1 < rc) (h2 : rc < 1) (n : ℕ) : Real.cos (vang (Rfam h1 h2 n).Δ 1) = (rc : ℝ) := by
  obtain ⟨ha, hb, hc⟩ := fam_real h1 h2 n
  rw [Erdos634.Draft.Wk22EquiInf.cos_vang1, ha, hb, hc]
  have ht := tF_pos h1 h2 n
  have htR : (0 : ℝ) < (tF rc n : ℝ) := by exact_mod_cast ht
  have hb2 := bF_sq_real h1 h2 n
  rw [div_eq_iff (by positivity)]
  nlinarith [hb2]

/-- the cosine sum of the three angles of a family triangle -/
theorem cosSum_fam (h1 : -1 < rc) (h2 : rc < 1) (n : ℕ) :
    Real.cos (vang (Rfam h1 h2 n).Δ 0) + Real.cos (vang (Rfam h1 h2 n).Δ 1) + Real.cos (vang (Rfam h1 h2 n).Δ 2)
      = (rc : ℝ) + (1 + (tF rc n : ℝ)) * (1 - (rc : ℝ)) / (bF rc n : ℝ) := by
  obtain ⟨ha, hb, hc⟩ := fam_real h1 h2 n
  have ht := tF_pos h1 h2 n
  have htR : (0 : ℝ) < (tF rc n : ℝ) := by exact_mod_cast ht
  have hbp := bF_pos h1 h2 n
  have hbR : (0 : ℝ) < (bF rc n : ℝ) := by exact_mod_cast hbp
  have hb2 := bF_sq_real h1 h2 n
  have c0 : Real.cos (vang (Rfam h1 h2 n).Δ 0) = (1 - (rc : ℝ) * (tF rc n : ℝ)) / (bF rc n : ℝ) := by
    rw [Erdos634.Draft.Wk22EquiInf.cos_vang0, ha, hb, hc, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (bF rc n : ℝ) * hb2
  have c2 : Real.cos (vang (Rfam h1 h2 n).Δ 2) = ((tF rc n : ℝ) - (rc : ℝ)) / (bF rc n : ℝ) := by
    rw [Erdos634.LaczThm33If.cos_vang2, ha, hb, hc, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (bF rc n : ℝ) * hb2
  rw [c0, c2, cos_vang1_fam h1 h2 n]
  field_simp
  ring

theorem shapeOf_cos_sum (T : Tri) :
    ((shapeOf T).map Real.cos).sum = Real.cos (vang T 0) + Real.cos (vang T 1) + Real.cos (vang T 2) := by
  unfold shapeOf
  simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton]
  have e0 : angleAt T 0 = vang T 0 := rfl
  have e1 : angleAt T 1 = vang T 1 := rfl
  have e2 : angleAt T 2 = vang T 2 := rfl
  rw [e0, e1, e2]
  ring

/-- **R10.4.**  Different parameters give different shapes. -/
theorem shapeOf_inj (h1 : -1 < rc) (h2 : rc < 1) : Function.Injective (fun n : ℕ => shapeOf (Rfam h1 h2 n).Δ) := by
  intro n m h
  have hs : ((shapeOf (Rfam h1 h2 n).Δ).map Real.cos).sum = ((shapeOf (Rfam h1 h2 m).Δ).map Real.cos).sum := by
    simp only at h; rw [h]
  rw [shapeOf_cos_sum, shapeOf_cos_sum, cosSum_fam h1 h2 n, cosSum_fam h1 h2 m] at hs
  have hbn : (0 : ℝ) < (bF rc n : ℝ) := by exact_mod_cast bF_pos h1 h2 n
  have hbm : (0 : ℝ) < (bF rc m : ℝ) := by exact_mod_cast bF_pos h1 h2 m
  have hrc : (0 : ℝ) < 1 - (rc : ℝ) := by
    have : rc < 1 := h2
    have : (rc : ℝ) < 1 := by exact_mod_cast this
    linarith
  have hs2 : (1 + (tF rc n : ℝ)) * (1 - (rc : ℝ)) / (bF rc n : ℝ) = (1 + (tF rc m : ℝ)) * (1 - (rc : ℝ)) / (bF rc m : ℝ) := by linarith
  rw [div_eq_div_iff hbn.ne' hbm.ne'] at hs2
  have E : (1 + tF rc n) * bF rc m = (1 + tF rc m) * bF rc n := by
    have : ((1 + (tF rc n : ℝ)) * (bF rc m : ℝ) - (1 + (tF rc m : ℝ)) * (bF rc n : ℝ)) * (1 - (rc : ℝ)) = 0 := by linarith
    have h0 : (1 + (tF rc n : ℝ)) * (bF rc m : ℝ) - (1 + (tF rc m : ℝ)) * (bF rc n : ℝ) = 0 := by
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h hrc.ne'
    have : (1 + (tF rc n : ℝ)) * (bF rc m : ℝ) = (1 + (tF rc m : ℝ)) * (bF rc n : ℝ) := by linarith
    exact_mod_cast this
  have hb := bF_sq h1 h2 n
  have hb' := bF_sq h1 h2 m
  have key : 2 * (1 + rc) * ((tF rc n - tF rc m) * (1 - tF rc n * tF rc m)) = 0 := by
    linear_combination ((1 + tF rc n) * bF rc m + (1 + tF rc m) * bF rc n) * E
      + ((bF rc m) ^ 2 + 2 * (1 + rc) * tF rc m) * hb - ((bF rc n) ^ 2 + 2 * (1 + rc) * tF rc n) * hb'
  have hrc1 : 0 < 2 * (1 + rc) := by linarith
  have h0 : (tF rc n - tF rc m) * (1 - tF rc n * tF rc m) = 0 := by
    rcases mul_eq_zero.mp key with h | h
    · exact absurd h hrc1.ne'
    · exact h
  have tn := tF_pos h1 h2 n
  have tm := tF_pos h1 h2 m
  have tn1 := tF_lt_one h1 h2 n
  have tm1 := tF_lt_one h1 h2 m
  have ht : tF rc n = tF rc m := by
    rcases mul_eq_zero.mp h0 with h | h
    · linarith
    · nlinarith
  exact tF_inj h1 h2 ht

/-- **R10.4 (statement).**  For a rational `rc` in `(-1, 1)` there are rational triangles `R n` with `cos` of the angle at vertex 1 equal to `rc` and pairwise different shapes. -/
theorem exists_family (h1 : -1 < rc) (h2 : rc < 1) :
    ∃ R : ℕ → RTri, (∀ n, Real.cos (vang (R n).Δ 1) = (rc : ℝ)) ∧ Function.Injective (fun n => shapeOf (R n).Δ) :=
  ⟨Rfam h1 h2, cos_vang1_fam h1 h2, shapeOf_inj h1 h2⟩

/-- witness: `rc = 0`, the triangles `(16/63, 65/63, 1)` and the next one exist with different shapes -/
theorem family_witness_diff : shapeOf (Rfam (by norm_num : (-1 : ℚ) < 0) (by norm_num : (0 : ℚ) < 1) 0).Δ ≠
    shapeOf (Rfam (by norm_num : (-1 : ℚ) < 0) (by norm_num : (0 : ℚ) < 1) 1).Δ := fun h =>
  absurd (shapeOf_inj (by norm_num : (-1 : ℚ) < 0) (by norm_num : (0 : ℚ) < 1) h) (by norm_num)

#print axioms Erdos634.Draft.Wk69.exists_family
#print axioms Erdos634.Draft.Wk69.family_witness_diff

end Erdos634.Draft.Wk69
