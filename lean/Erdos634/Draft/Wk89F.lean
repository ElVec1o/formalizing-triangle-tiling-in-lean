import Erdos634.Draft.LaczFormal9z6
import Erdos634.Draft.LaczFormalREG6V01
import Erdos634.Congruence
import Erdos634.Draft.LaczFormalRGCaseVWit

/-!
# Wk89F (T-extra): DCG 48 (2012), Theorem 2.1 existence (i), with the angles `alpha, beta, gamma` PRESCRIBED, as printed

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, Theorem 2.1 (i), pp. 332-334).

Finding of the statement-match read: `Laczkovich9z6.thm21_exist_i` takes the parallelogram and two integers `p, q`, but NOT the angles; its conclusion does not say which
angles the tile has.  The print (p. 334) says: "whenever the polygon A and the angles alpha, beta, gamma satisfy the conditions, then A has a regular tiling with congruent
triangles of angles alpha, beta, gamma".  So that theorem alone is weaker than the printed existence.  `thm21_exist_i_printed` closes this (same construction, `para_tiling`):
for a parallelogram with an angle `gamma`, whose adjacent sides have ratio `(p/q) sin alpha / sin beta` (either order), there is a regular tiling by `2 p q` congruent
triangles with model angles exactly `alpha, beta, gamma` at the vertices `0, 1, 2`, with `Concl1`.
Witnesses: the `sqrt 3 x 1` rectangle with `(alpha, beta, gamma) = (pi/6, pi/3, pi/2)`: `thm21_exist_i_printed_witness` (ratio read as `side0/side1`, the branch that
relabels the model) and `thm21_exist_i_printed_witness_other` (ratio read as `side1/side0`).
-/

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal.RG Erdos634.TilePlacement
  Erdos634.CertCoord
open Erdos634.Draft.LaczFormal.REG6 (rotPoly rot_side rot_angle rot_carrier)

namespace Erdos634.Draft.Wk89

/-- relabel the model triangle of a congruent region dissection -/
noncomputable def relabelC {N : ℕ} (C : CongruentRegionDissection N) (τ : Equiv.Perm (Fin 3)) : CongruentRegionDissection N where
  toRegionDissection := C.toRegionDissection
  model := C.model.relabel τ
  tiles_congruent := fun i => (C.tiles_congruent i).relabel τ

theorem swap_angles (T : Tri) :
    (T.relabel (Equiv.swap 0 1)).angleAt 0 = T.angleAt 1 ∧ (T.relabel (Equiv.swap 0 1)).angleAt 1 = T.angleAt 0 ∧
      (T.relabel (Equiv.swap 0 1)).angleAt 2 = T.angleAt 2 := by
  have e0 : (Equiv.swap (0 : Fin 3) 1) 0 = 1 := by decide
  have e1 : (Equiv.swap (0 : Fin 3) 1) 1 = 0 := by decide
  have e2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
  have a1 : (0 : Fin 3) + 1 = 1 := by decide
  have a2 : (0 : Fin 3) + 2 = 2 := by decide
  have b1 : (1 : Fin 3) + 1 = 2 := by decide
  have b2 : (1 : Fin 3) + 2 = 0 := by decide
  have c1 : (2 : Fin 3) + 1 = 0 := by decide
  have c2 : (2 : Fin 3) + 2 = 1 := by decide
  unfold Tri.angleAt cornerAngle
  simp only [Tri.relabel_pts, a1, a2, b1, b2, c1, c2, e0, e1, e2]
  exact ⟨EuclideanGeometry.angle_comm _ _ _, EuclideanGeometry.angle_comm _ _ _, EuclideanGeometry.angle_comm _ _ _⟩

theorem regular_swap {N : ℕ} (C : CongruentRegionDissection N) (h : RegularPQ C) : RegularPQ (relabelC C (Equiv.swap 0 1)) := by
  obtain ⟨idx, hang, hcnt⟩ := h
  obtain ⟨s0, s1, s2⟩ := swap_angles C.model
  set τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 with hτ
  refine ⟨fun i => (idx i).trans τ, fun i v => ?_, fun X => ?_⟩
  · have key : ∀ l : Fin 3, (C.model.relabel τ).angleAt (τ l) = C.model.angleAt l := by
      intro l
      have h3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
      have t0 : τ 0 = 1 := by rw [hτ]; decide
      have t1 : τ 1 = 0 := by rw [hτ]; decide
      have t2 : τ 2 = 2 := by rw [hτ]; decide
      rcases h3 l with rfl | rfl | rfl
      · rw [t0, s1]
      · rw [t1, s0]
      · rw [t2, s2]
    show (C.model.relabel τ).angleAt (τ (idx i v)) = (C.tile i).angleAt v
    rw [key]; exact hang i v
  · have key : ∀ l : Fin 3, cntR (relabelC C τ) (fun i => (idx i).trans τ) X l = cntR C idx X (τ.symm l) := by
      intro l
      unfold cntR
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply]
      show (C.tile x.1).pts x.2 = X ∧ τ (idx x.1 x.2) = l ↔ (C.tile x.1).pts x.2 = X ∧ idx x.1 x.2 = τ.symm l
      rw [Equiv.eq_symm_apply]
    have t0 : τ.symm 0 = 1 := by rw [hτ]; decide
    have t1 : τ.symm 1 = 0 := by rw [hτ]; decide
    rw [key, key, t0, t1]
    exact (hcnt X).symm

/-- two angle pairs with equal sum and proportional sines are equal -/
theorem angle_pair_unique {A B α β : ℝ} (hA : 0 < A) (hα : 0 < α) (hs : A + B = α + β) (hAπ : A < Real.pi)
    (hαπ : α < Real.pi) (h0 : 0 < α + β) (hlt : α + β < Real.pi) (h : Real.sin A * Real.sin β = Real.sin B * Real.sin α) :
    A = α ∧ B = β := by
  have hB : B = α + β - A := by linarith
  have hβ : β = α + β - α := by ring
  have key : Real.sin (α + β) * Real.sin (A - α) = 0 := by
    have e1 : Real.sin B = Real.sin (α + β) * Real.cos A - Real.cos (α + β) * Real.sin A := by
      rw [hB, Real.sin_sub]
    have e2 : Real.sin β = Real.sin (α + β) * Real.cos α - Real.cos (α + β) * Real.sin α := by
      conv_lhs => rw [hβ, Real.sin_sub]
    rw [e1, e2] at h
    rw [Real.sin_sub]
    linear_combination h
  have hsn : 0 < Real.sin (α + β) := Real.sin_pos_of_pos_of_lt_pi h0 hlt
  have h2 : Real.sin (A - α) = 0 := by
    rcases mul_eq_zero.1 key with h | h
    · exact absurd h hsn.ne'
    · exact h
  have h3 : A - α = 0 :=
    (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1 h2
  exact ⟨by linarith, by linarith⟩

/-- **Theorem 2.1 existence (i), as printed**: the angles are prescribed. -/
theorem thm21_exist_i_printed (P : ConvPoly 4) (hpg : P.v 0 + P.v 2 = P.v 1 + P.v 3)
    (α β γ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi)
    (hang : ∃ i, P.angle i = γ) (p q : ℕ) (hp : 0 < p) (hq : 0 < q)
    (hratio : P.side 0 / P.side 1 = (p : ℝ) / q * (Real.sin α / Real.sin β) ∨
      P.side 1 / P.side 0 = (p : ℝ) / q * (Real.sin α / Real.sin β)) :
    ∃ T : PolyTiling (p * q * 2) 4, T.P = P ∧ RegularPQ T.C ∧ angleAt T.C.model 0 = α ∧ angleAt T.C.model 1 = β ∧
      angleAt T.C.model 2 = γ ∧ Concl1 T.C T.P := by
  obtain ⟨i, hi⟩ := hang
  have hpi := Real.pi_pos
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hsα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα (by linarith)
  have hsβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ (by linarith)
  have h4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  -- parallelogram identity at every start vertex
  have hall : ∀ k : Fin 4, P.v k + P.v (k + 2) = P.v (k + 1) + P.v (k + 3) := by
    intro k
    rcases h4 k with rfl | rfl | rfl | rfl
    · exact hpg
    · show P.v 1 + P.v 3 = P.v 2 + P.v 0
      rw [add_comm (P.v 2), hpg]
    · show P.v 2 + P.v 0 = P.v 3 + P.v 1
      rw [add_comm (P.v 2), hpg, add_comm]
    · show P.v 3 + P.v 1 = P.v 0 + P.v 2
      rw [add_comm (P.v 3), ← hpg]
  -- opposite sides are equal
  have hopp : ∀ k : Fin 4, P.side (k + 2) = P.side k := by
    intro k
    unfold ConvPoly.side
    have e : k + 2 + 1 = k + 3 := by
      rw [add_assoc]; congr 1
    rw [e]
    have hv : P.v (k + 2) - P.v (k + 3) = P.v (k + 1) - P.v k := by
      have := hall k
      have h2 : P.v (k + 2) = P.v (k + 1) + P.v (k + 3) - P.v k := by rw [← this]; abel
      rw [h2]; abel
    rw [dist_eq_norm, dist_eq_norm, hv, ← norm_neg, neg_sub]
  set P' := rotPoly P i with hP'
  have hpg' : P'.v 0 + P'.v 2 = P'.v 1 + P'.v 3 := by
    show P.v (0 + i) + P.v (2 + i) = P.v (1 + i) + P.v (3 + i)
    rw [zero_add, add_comm 2 i, add_comm 1 i, add_comm 3 i]; exact hall i
  have hang' : P'.angle 0 = γ := by rw [hP', rot_angle, zero_add]; exact hi
  have hW : dist (P'.v 0) (P'.v 3) = P'.side 1 := by
    unfold ConvPoly.side
    have e : (1 : Fin 4) + 1 = 2 := by decide
    rw [e]
    have hv : P'.v 1 - P'.v 2 = P'.v 0 - P'.v 3 := by
      have h2 : P'.v 2 = P'.v 1 + P'.v 3 - P'.v 0 := by rw [← hpg']; abel
      rw [h2]; abel
    rw [dist_eq_norm, dist_eq_norm, hv]
  have hU : dist (P'.v 0) (P'.v 1) = P'.side 0 := by
    unfold ConvPoly.side; rw [zero_add]
  have hU0 : 0 < P'.side 0 := Erdos634.Laczkovich9z3.side_pos P' 0
  have hW0 : 0 < P'.side 1 := Erdos634.Laczkovich9z3.side_pos P' 1
  have hratio' : P'.side 0 / P'.side 1 = (p : ℝ) / q * (Real.sin α / Real.sin β) ∨
      P'.side 1 / P'.side 0 = (p : ℝ) / q * (Real.sin α / Real.sin β) := by
    have e0 : P'.side 0 = P.side i := by rw [hP', rot_side, zero_add]
    have e1 : P'.side 1 = P.side (i + 1) := by rw [hP', rot_side, add_comm]
    have f2 : P.side 2 = P.side 0 := by simpa using hopp 0
    have f3 : P.side 3 = P.side 1 := by
      have := hopp 1
      rwa [show (1 : Fin 4) + 2 = 3 by decide] at this
    rw [e0, e1]
    rcases h4 i with rfl | rfl | rfl | rfl
    · rw [show (0 : Fin 4) + 1 = 1 by decide]; exact hratio
    · rw [show (1 : Fin 4) + 1 = 2 by decide, f2]; exact hratio.symm
    · rw [show (2 : Fin 4) + 1 = 3 by decide, f2, f3]; exact hratio
    · rw [show (3 : Fin 4) + 1 = 0 by decide, f3]; exact hratio.symm
  -- the tile angles are determined by the side ratio
  have solve : ∀ {N : ℕ} (C : CongruentRegionDissection N) (x y : ℝ), 0 < x → 0 < y → x + y = α + β →
      angleAt C.model 2 = γ → slen C 0 / slen C 1 = Real.sin x / Real.sin y →
      angleAt C.model 0 = x ∧ angleAt C.model 1 = y := by
    intro N C x y hx hy hxy h2 hr
    have hs : angleAt C.model 0 + angleAt C.model 1 + angleAt C.model 2 = Real.pi := C.model.angleAt_sum
    have p0 : 0 < angleAt C.model 0 := Erdos634.MarchFlank.cornerAngle_pos C.model 0
    have p1 : 0 < angleAt C.model 1 := Erdos634.MarchFlank.cornerAngle_pos C.model 1
    have e : Real.sin (angleAt C.model 0) / Real.sin (angleAt C.model 1) = slen C 0 / slen C 1 := sin_ratio_eq C
    rw [hr] at e
    have s1 : 0 < Real.sin (angleAt C.model 1) := Erdos634.Laczkovich9z6.sin_pos_of_model C 1
    have sy : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy (by linarith)
    rw [div_eq_div_iff s1.ne' sy.ne'] at e
    refine angle_pair_unique p0 hx (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) ?_
    rw [e]; ring
  have finish : ∀ T : PolyTiling (p * q * 2) 4, T.P = P' → RegularPQ T.C → angleAt T.C.model 0 = α →
      angleAt T.C.model 1 = β → angleAt T.C.model 2 = γ →
      ∃ T : PolyTiling (p * q * 2) 4, T.P = P ∧ RegularPQ T.C ∧ angleAt T.C.model 0 = α ∧ angleAt T.C.model 1 = β ∧
        angleAt T.C.model 2 = γ ∧ Concl1 T.C T.P := by
    intro T hTP hreg a0 a1 a2
    refine ⟨⟨T.C, P, by rw [T.region_eq, hTP, hP', rot_carrier]⟩, rfl, hreg, a0, a1, a2, ⟨rfl, hall⟩, ⟨i, ?_⟩, ?_⟩
    · show P.angle i = angleAt T.C.model 2
      rw [hi, a2]
    · show (∃ r : ℚ, P.side 0 / P.side 1 = r * (Real.sin (angleAt T.C.model 0) / Real.sin (angleAt T.C.model 1))) ∨
        (∃ r : ℚ, P.side 1 / P.side 0 = r * (Real.sin (angleAt T.C.model 0) / Real.sin (angleAt T.C.model 1)))
      rw [a0, a1]
      rcases hratio with h | h
      · exact Or.inl ⟨(p : ℚ) / q, by rw [h]; push_cast; ring⟩
      · exact Or.inr ⟨(p : ℚ) / q, by rw [h]; push_cast; ring⟩
  rcases hratio' with hr | hr
  · -- `U / W = r`: the tile of `para_tiling p q` has `(angle 0, angle 1) = (β, α)`; swap the labels
    obtain ⟨T, hTP, hreg, h0, h1, h2⟩ := Erdos634.Laczkovich9z5.para_tiling P' hpg' p q hp hq
    have hsl : slen T.C 0 / slen T.C 1 = Real.sin β / Real.sin α := by
      rw [h0, h1, hW, hU]
      have hUW : P'.side 0 = (p : ℝ) / q * (Real.sin α / Real.sin β) * P'.side 1 := by
        rw [← hr]; field_simp
      rw [hUW]
      have := hW0.ne'
      field_simp
    obtain ⟨a0, a1⟩ := solve T.C β α hβ hα (add_comm _ _) (h2.trans hang') hsl
    obtain ⟨s0, s1, s2⟩ := swap_angles T.C.model
    refine finish ⟨relabelC T.C (Equiv.swap 0 1), P', T.region_eq.trans (by rw [hTP])⟩ rfl (regular_swap T.C hreg) ?_ ?_ ?_
    · exact s0.trans a1
    · exact s1.trans a0
    · exact s2.trans (h2.trans hang')
  · -- `W / U = r`: `para_tiling q p` has the angles in the right order
    obtain ⟨T, hTP, hreg, h0, h1, h2⟩ := Erdos634.Laczkovich9z5.para_tiling P' hpg' q p hq hp
    have hsl : slen T.C 0 / slen T.C 1 = Real.sin α / Real.sin β := by
      rw [h0, h1, hW, hU]
      have hWU : P'.side 1 = (p : ℝ) / q * (Real.sin α / Real.sin β) * P'.side 0 := by
        rw [← hr]; field_simp
      rw [hWU]
      have := hU0.ne'
      field_simp
    obtain ⟨a0, a1⟩ := solve T.C α β hα hβ rfl (h2.trans hang') hsl
    have en : q * p * 2 = p * q * 2 := by rw [Nat.mul_comm q p]
    have main : ∀ n : ℕ, n = p * q * 2 → ∀ T : PolyTiling n 4, T.P = P' → RegularPQ T.C → angleAt T.C.model 0 = α →
        angleAt T.C.model 1 = β → angleAt T.C.model 2 = γ →
        ∃ T : PolyTiling (p * q * 2) 4, T.P = P ∧ RegularPQ T.C ∧ angleAt T.C.model 0 = α ∧ angleAt T.C.model 1 = β ∧
          angleAt T.C.model 2 = γ ∧ Concl1 T.C T.P := by
      intro n hn
      subst hn
      exact finish
    exact main _ en T hTP hreg a0 a1 (h2.trans hang')

/-! ### witnesses: the `sqrt 3 x 1` rectangle, in both readings of the side ratio (both branches of the proof) -/

theorem s3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)

noncomputable def rect31 : ConvPoly 4 := Erdos634.Draft.LaczFormal.RG.rectPoly (Real.sqrt 3) 1 s3pos one_pos

theorem rect31_hpg : rect31.v 0 + rect31.v 2 = rect31.v 1 + rect31.v 3 := by
  show mkPt 0 0 + mkPt (Real.sqrt 3) 1 = mkPt (Real.sqrt 3) 0 + mkPt 0 1
  ext k; fin_cases k <;> simp [mkPt]

theorem rect31_side0 : rect31.side 0 = Real.sqrt 3 := by
  show dist (mkPt 0 0) (mkPt (Real.sqrt 3) 0) = _
  rw [Erdos634.Laczkovich9z3.dist_plane]
  simp [Real.sqrt_sq s3pos.le]

theorem rect31_side1 : rect31.side 1 = 1 := by
  show dist (mkPt (Real.sqrt 3) 0) (mkPt (Real.sqrt 3) 1) = _
  rw [Erdos634.Laczkovich9z3.dist_plane]
  simp

theorem rect31_angle : rect31.angle 0 = Real.pi / 2 := by
  show EuclideanGeometry.angle (mkPt 0 1) (mkPt 0 0) (mkPt (Real.sqrt 3) 0) = _
  unfold EuclideanGeometry.angle
  apply InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _ |>.1
  simp [PiLp.inner_apply, Fin.sum_univ_two]

theorem sin_ratio_30_60 : Real.sin (Real.pi / 6) / Real.sin (Real.pi / 3) = 1 / Real.sqrt 3 := by
  rw [Real.sin_pi_div_six, Real.sin_pi_div_three]; field_simp

/-- witness, first reading (`side0/side1`), angles `(pi/6, pi/3, pi/2)`: 6 tiles. -/
theorem thm21_exist_i_printed_witness :
    ∃ T : PolyTiling (3 * 1 * 2) 4, T.P = rect31 ∧ RegularPQ T.C ∧ angleAt T.C.model 0 = Real.pi / 6 ∧
      angleAt T.C.model 1 = Real.pi / 3 ∧ angleAt T.C.model 2 = Real.pi / 2 ∧ Concl1 T.C T.P := by
  have hpi := Real.pi_pos
  refine thm21_exist_i_printed rect31 rect31_hpg _ _ _ (by positivity) (by positivity) (by positivity) (by ring)
    ⟨0, rect31_angle⟩ 3 1 (by norm_num) one_pos (Or.inl ?_)
  rw [rect31_side0, rect31_side1, sin_ratio_30_60]
  have := s3pos.ne'
  push_cast; field_simp
  rw [Real.sq_sqrt (by norm_num)]

/-- witness, second reading (`side1/side0`), angles `(pi/6, pi/3, pi/2)`: `side1/side0 = 1/sqrt 3 = 1 * (sin pi/6 / sin pi/3)`, 2 tiles. -/
theorem thm21_exist_i_printed_witness_other :
    ∃ T : PolyTiling (1 * 1 * 2) 4, T.P = rect31 ∧ RegularPQ T.C ∧ angleAt T.C.model 0 = Real.pi / 6 ∧
      angleAt T.C.model 1 = Real.pi / 3 ∧ angleAt T.C.model 2 = Real.pi / 2 ∧ Concl1 T.C T.P := by
  have hpi := Real.pi_pos
  refine thm21_exist_i_printed rect31 rect31_hpg _ _ _ (by positivity) (by positivity) (by positivity) (by ring)
    ⟨0, rect31_angle⟩ 1 1 one_pos one_pos (Or.inr ?_)
  rw [rect31_side0, rect31_side1, sin_ratio_30_60]
  simp

end Erdos634.Draft.Wk89

#print axioms Erdos634.Draft.Wk89.thm21_exist_i_printed
#print axioms Erdos634.Draft.Wk89.thm21_exist_i_printed_witness
#print axioms Erdos634.Draft.Wk89.thm21_exist_i_printed_witness_other
