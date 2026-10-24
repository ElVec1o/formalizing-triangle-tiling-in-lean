import Erdos634.Draft.BeesonFan4Corner
import Erdos634.Draft.BeesonFan4L75

/-!
# VertexFan 4, part 8: Beeson Lemma 7.5, Case 2, on a real `CongruentDissection` (corner-tile facts DERIVED)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974 v7, Lemma 7.5), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

`l75_case2_real`: the printed Case 2 (`x y = 0`) for a real isosceles dissection (same hypotheses as `BeesonFan3.l75_case1_real`, plus `gamma = alpha + beta`
i.e. the right angle, and `alpha/beta` irrational).  The two corner-tile facts of the printed proof are NOT hypotheses here:
* at the apex `B` (target angle `2 alpha`) the corner tile has its angle `alpha` (`apex_index`: `mA j + x mA0 + y mA1 + z mA2 = 2 mA2` with `mA1 = mA0 + mA2` and
  `alpha/beta` irrational forces `j = 2`), so its edge on `AB` is a `b` or `c` edge: `q != 0 or r != 0` (`side_corner`);
* at the base vertex `A` (target angle `beta`) the corner tile has its angle `beta` (`base_index`), so its edge on `AC` is an `a` or `c` edge: `s != 0 or u != 0`.
Conclusion in the form of the corpus's walk interface (multiplicities, not the actual edge set): `y = w = 0` and there are multiplicities with
`lam = p a + q b` (no `c` edge counted on `AB`) and `2 a lam = u c` (`AC` counted as `c` edges only).
-/

open Erdos634.Geometry Erdos634.EdgeWordConversion Erdos634.BeesonMap22a Erdos634.BeesonFan3 Erdos634.BeesonMap24b

namespace Erdos634.BeesonFan4

theorem lin_dep {N : ℕ} (D : CongruentDissection N) (hirr : ¬ ∃ q : ℚ, mA D 2 = (q : ℝ) * mA D 0) (u v : ℤ)
    (h : (u : ℝ) * mA D 0 = (v : ℝ) * mA D 2) : u = 0 ∧ v = 0 := by
  have h0 : 0 < mA D 0 := Erdos634.MarchFlank.cornerAngle_pos D.model 0
  by_cases hv : v = 0
  · subst hv
    have hu : (u : ℝ) = 0 := by
      have : (u : ℝ) * mA D 0 = 0 := by simpa using h
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h h0.ne'
    exact ⟨by exact_mod_cast hu, rfl⟩
  · exfalso
    apply hirr
    have hvR : (v : ℝ) ≠ 0 := by exact_mod_cast hv
    refine ⟨(u : ℚ) / v, ?_⟩
    push_cast
    field_simp
    linarith

theorem apex_index {N : ℕ} (D : CongruentDissection N) (hirr : ¬ ∃ q : ℚ, mA D 2 = (q : ℝ) * mA D 0)
    (hγ : mA D 1 = mA D 0 + mA D 2) (i : Fin N) (j c : Fin 3)
    (hθ : (D.tile i).localAngle (D.target.pts c) = mA D j) (htA : tA D c = 2 * mA D 2) : j = 2 := by
  obtain ⟨x, y, z, h⟩ := corner_decomp_with D c i
  rw [hθ, htA, hγ] at h
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  rcases hj with rfl | rfl | rfl
  · exfalso
    have := lin_dep D hirr (1 + x + y) (2 - y - z) (by push_cast; linarith)
    omega
  · exfalso
    rw [hγ] at h
    have := lin_dep D hirr (1 + x + y) (1 - y - z) (by push_cast; linarith)
    omega
  · rfl

theorem base_index {N : ℕ} (D : CongruentDissection N) (hirr : ¬ ∃ q : ℚ, mA D 2 = (q : ℝ) * mA D 0)
    (hγ : mA D 1 = mA D 0 + mA D 2) (i : Fin N) (j c : Fin 3)
    (hθ : (D.tile i).localAngle (D.target.pts c) = mA D j) (htA : tA D c = mA D 0) : j = 0 := by
  obtain ⟨x, y, z, h⟩ := corner_decomp_with D c i
  rw [hθ, htA, hγ] at h
  have h0 : 0 < mA D 0 := Erdos634.MarchFlank.cornerAngle_pos D.model 0
  have h2 : 0 < mA D 2 := Erdos634.MarchFlank.cornerAngle_pos D.model 2
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  rcases hj with rfl | rfl | rfl
  · rfl
  · exfalso
    rw [hγ] at h
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) x) h0.le
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) y) (add_pos h0 h2).le
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) z) h2.le
    linarith
  · exfalso
    have := lin_dep D hirr (1 - x - y) (1 + y + z) (by push_cast; linarith)
    omega

theorem apex_angle {N : ℕ} (D : CongruentDissection N) (hγ : mA D 1 = mA D 0 + mA D 2)
    (hiso : dist (D.target.pts 0) (D.target.pts 1) = dist (D.target.pts 1) (D.target.pts 2))
    (hbase : EuclideanGeometry.angle (D.target.pts 1) (D.target.pts 0) (D.target.pts 2) =
      EuclideanGeometry.angle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2)) :
    tA D 0 = mA D 0 ∧ tA D 1 = 2 * mA D 2 := by
  have h0 : tA D 0 = mA D 0 := hbase
  have hbaseeq : EuclideanGeometry.angle (D.target.pts 1) (D.target.pts 0) (D.target.pts 2) =
      EuclideanGeometry.angle (D.target.pts 1) (D.target.pts 2) (D.target.pts 0) :=
    EuclideanGeometry.angle_eq_angle_of_dist_eq (by rw [dist_comm]; exact hiso)
  have h2 : tA D 2 = tA D 0 := by
    have : tA D 2 = EuclideanGeometry.angle (D.target.pts 0) (D.target.pts 2) (D.target.pts 1) := rfl
    rw [this, EuclideanGeometry.angle_comm]
    exact hbaseeq.symm
  have hsum := Erdos634.Geometry.cornerAngle_sum D.target
  have hsumA := mA_sum D
  have e1 : tA D 1 = cornerAngle (D.target.pts 2) (D.target.pts 1) (D.target.pts 0) := rfl
  have e0 : tA D 0 = cornerAngle (D.target.pts 1) (D.target.pts 0) (D.target.pts 2) := rfl
  have e2 : tA D 2 = cornerAngle (D.target.pts 0) (D.target.pts 2) (D.target.pts 1) := rfl
  refine ⟨h0, ?_⟩
  rw [← e0, ← e1, ← e2] at hsum
  linarith

/-- **Beeson Lemma 7.5, Case 2, real dissection.** -/
theorem l75_case2_real {N : ℕ} (D : CongruentDissection N) {lam : ℝ} (hirr : Irrational lam) (hlam0 : 0 < lam)
    (hlam : 2 * lam ^ 2 = N)
    (hright : sideLen D 0 ^ 2 + sideLen D 1 ^ 2 = sideLen D 2 ^ 2) (hc : sideLen D 2 = 1)
    (hiso : dist (D.target.pts 0) (D.target.pts 1) = dist (D.target.pts 1) (D.target.pts 2))
    (hbase : EuclideanGeometry.angle (D.target.pts 1) (D.target.pts 0) (D.target.pts 2) =
      EuclideanGeometry.angle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2))
    (hαβ : ¬ ∃ q : ℚ, mA D 2 = (q : ℝ) * mA D 0) (hγ : mA D 1 = mA D 0 + mA D 2)
    {x y z w : ℚ} (ha : sideLen D 0 = x * lam + y) (hb : sideLen D 1 = z * lam + w) (hxy0 : x * y = 0) :
    y = 0 ∧ w = 0 ∧ ∃ p q r s t u : ℕ, lam = p * sideLen D 0 + q * sideLen D 1 + r ∧
      2 * sideLen D 0 * lam = s * sideLen D 0 + t * sideLen D 1 + u ∧ r = 0 ∧ s = 0 ∧ t = 0 := by
  obtain ⟨hAB, hAC⟩ := l74_shape D hlam0 hlam hright hc hiso hbase
  obtain ⟨hA0, hB1⟩ := apex_angle D hγ hiso hbase
  have hm01 : D.model.pts 0 ≠ D.model.pts 1 := fun h => by
    have := D.model.indep.injective h; exact absurd this (by decide)
  have hm12 : D.model.pts 1 ≠ D.model.pts 2 := fun h => by
    have := D.model.indep.injective h; exact absurd this (by decide)
  have ha0 : 0 < sideLen D 0 := dist_pos.mpr hm01
  have hb0 : 0 < sideLen D 1 := dist_pos.mpr hm12
  -- corner tile at B (apex) on side AB
  obtain ⟨i, v, j, p, q, r, hv, hang, hsumB, m, hm, hcnt⟩ :=
    side_corner D 0 (V := D.target.pts 1) (Or.inr rfl)
  have hθ : (D.tile i).localAngle (D.target.pts 1) = mA D j := by
    rw [← hv, Erdos634.Geometry.Tri.localAngle_vertex]; exact hang
  have hj : j = 2 := apex_index D hαβ hγ i j 1 hθ hB1
  subst hj
  have hFB : q ≠ 0 ∨ r ≠ 0 := by
    have hm0 : m ≠ 0 := hm
    fin_cases m
    · exact absurd rfl hm0
    · left; simp at hcnt; omega
    · right; simp at hcnt; omega
  -- corner tile at A on side AC (side 2)
  obtain ⟨i', v', j', s, t, u, hv', hang', hsumA, m', hm', hcnt'⟩ :=
    side_corner D 2 (V := D.target.pts 0) (Or.inr rfl)
  have hθ' : (D.tile i').localAngle (D.target.pts 0) = mA D j' := by
    rw [← hv', Erdos634.Geometry.Tri.localAngle_vertex]; exact hang'
  have hj' : j' = 0 := base_index D hαβ hγ i' j' 0 hθ' hA0
  subst hj'
  have hFA : s ≠ 0 ∨ u ≠ 0 := by
    have hm1 : m' ≠ 1 := hm'
    fin_cases m'
    · left; simp at hcnt'; omega
    · exact absurd rfl hm1
    · right; simp at hcnt'; omega
  have h1 : (p : ℝ) * sideLen D 0 + q * sideLen D 1 + r * sideLen D 2 = lam := hsumB.trans hAB
  have h2 : (s : ℝ) * sideLen D 0 + t * sideLen D 1 + u * sideLen D 2 = 2 * sideLen D 0 * lam :=
    hsumA.trans hAC
  rw [hc] at h1 h2
  have hab : sideLen D 0 ^ 2 + sideLen D 1 ^ 2 = 1 := by rw [hright, hc]; norm_num
  obtain ⟨hy, hw, hr, hs, ht⟩ := l75_case2_free hirr hlam0 hlam ha hb ha0 hb0 hab hxy0
    (p := p) (q := q) (r := r) (s := s) (t := t) (u := u) (by linarith) (by linarith) hFB hFA
  exact ⟨hy, hw, p, q, r, s, t, u, by linarith, by linarith, hr, hs, ht⟩

end Erdos634.BeesonFan4

#print axioms Erdos634.BeesonFan4.apex_index
#print axioms Erdos634.BeesonFan4.base_index
#print axioms Erdos634.BeesonFan4.apex_angle
#print axioms Erdos634.BeesonFan4.l75_case2_real
