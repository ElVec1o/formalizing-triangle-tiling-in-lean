import Mathlib
import Erdos634.Draft.BeesonMap27c
import Erdos634.Draft.BeesonThm11
import Erdos634.Draft.G3CAng
import Erdos634.Draft.HasSidesPerm
import Erdos634.BADFinal

/-!
# Beeson map, batch 28a: a REAL witness for the hypotheses of T-T10 / T-T8 (`BeesonMap27c.t10_dis`)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229v4, Theorems 8, 10, 11), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

`BeesonMap27c.t10_dis` takes a real `CongruentDissection N`, `3 alpha + 2 beta = pi`, `ThreeAlphaData`, and target angles
`(2 alpha, beta, alpha + beta)` at vertices `0, 1, 2`, and the non-similarity `hns`.  Batch 27c noted that these hypotheses are satisfied by the
28-tiling `beeson_thm11 2 28 4` (tile `(2,3,4)`, target `(12,14,16)`) only at the level of side lengths: there was no sides-to-angles bridge.
Here it is built: the law of cosines (`cos_s0`, `cos_s1`, `cos_s2`) gives `cos alpha = 7/8`, `cos beta = 11/16`, `cos gamma = -1/4` for the tile, the
identity `cos(2 alpha + beta) = -1/4` (with `alpha, beta < pi/3`) gives `gamma = 2 alpha + beta` and `3 alpha + 2 beta = pi`, and the target (relabelled with
`relabelCD` so that the side opposite vertex `0, 1, 2` is `14, 12, 16`) has `cos = 17/32, 11/16, 1/4`.  `t10_witness` exhibits every hypothesis of
`t10_dis` on this object; `t10_dis_applied` is `t10_dis` applied to it.
-/

open scoped Classical

namespace Erdos634.Draft.BeesonMap28a

open Erdos634.NormalPosition Erdos634.Geometry Erdos634.Draft.FDBBaseBetaE1 Erdos634.Draft.G3CAng Erdos634.BADL2 Erdos634.BeesonColoring
open Erdos634.Draft.FluxPaperWitness (cornerAngle_mem')

theorem eq_of_cos' (T : Erdos634.Geometry.Tri) (j : Fin 3) (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ Real.pi)
    (h : Real.cos (T.angleAt j) = Real.cos x) : T.angleAt j = x :=
  Real.injOn_cos (cornerAngle_mem' _ _ _) ⟨h0, h1⟩ h

theorem lt_third_of_cos (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ Real.pi) (h : 1 / 2 < Real.cos x) : x < Real.pi / 3 := by
  by_contra hc
  push_neg at hc
  have := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) h1 hc
  rw [Real.cos_pi_div_three] at this
  linarith

/-- sides `(2,3,4)` in order `σ` => the angle facts of the `(2,3,4)` tile. -/
theorem tile234 (T : Erdos634.Geometry.Tri) (σ : Equiv.Perm (Fin 3)) (o0 : T.oppLen (σ 0) = 2) (o1 : T.oppLen (σ 1) = 3)
    (o2 : T.oppLen (σ 2) = 4) :
    3 * T.angleAt (σ 0) + 2 * T.angleAt (σ 1) = Real.pi ∧ T.angleAt (σ 2) = 2 * T.angleAt (σ 0) + T.angleAt (σ 1) ∧
    Real.cos (T.angleAt (σ 0)) = 7 / 8 ∧ Real.cos (T.angleAt (σ 1)) = 11 / 16 ∧
    T.angleAt (σ 0) < Real.pi / 3 ∧ T.angleAt (σ 1) < Real.pi / 3 ∧
    0 < T.angleAt (σ 0) ∧ 0 < T.angleAt (σ 1) ∧
    Real.sin (T.angleAt (σ 0)) * Real.sin (T.angleAt (σ 1)) = 45 / 128 ∧
    Real.sin (T.angleAt (σ 0)) ^ 2 = 15 / 64 := by
  have hsum := sum_perm T σ
  have c0 : Real.cos (T.angleAt (σ 0)) = 7 / 8 := by
    rw [cos_s0 T σ (by rw [o1]; norm_num) (by rw [o2]; norm_num), o0, o1, o2]; norm_num
  have c1 : Real.cos (T.angleAt (σ 1)) = 11 / 16 := by
    rw [cos_s1 T σ (by rw [o0]; norm_num) (by rw [o2]; norm_num), o0, o1, o2]; norm_num
  have c2 : Real.cos (T.angleAt (σ 2)) = -1 / 4 := by
    rw [cos_s2 T σ (by rw [o0]; norm_num) (by rw [o1]; norm_num), o0, o1, o2]; norm_num
  have b0 := cornerAngle_mem' (T.pts (σ 0 + 1)) (T.pts (σ 0)) (T.pts (σ 0 + 2))
  have b1 := cornerAngle_mem' (T.pts (σ 1 + 1)) (T.pts (σ 1)) (T.pts (σ 1 + 2))
  have b2 := cornerAngle_mem' (T.pts (σ 2 + 1)) (T.pts (σ 2)) (T.pts (σ 2 + 2))
  change 0 ≤ T.angleAt (σ 0) ∧ T.angleAt (σ 0) ≤ Real.pi at b0
  change 0 ≤ T.angleAt (σ 1) ∧ T.angleAt (σ 1) ≤ Real.pi at b1
  change 0 ≤ T.angleAt (σ 2) ∧ T.angleAt (σ 2) ≤ Real.pi at b2
  set α := T.angleAt (σ 0) with hα
  set β := T.angleAt (σ 1) with hβ
  set γ := T.angleAt (σ 2) with hγ
  have hα3 : α < Real.pi / 3 := lt_third_of_cos α b0.1 b0.2 (by rw [c0]; norm_num)
  have hβ3 : β < Real.pi / 3 := lt_third_of_cos β b1.1 b1.2 (by rw [c1]; norm_num)
  have hαpos : 0 < α := by
    rcases b0.1.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h, Real.cos_zero] at c0; norm_num at c0
  have hβpos : 0 < β := by
    rcases b1.1.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h, Real.cos_zero] at c1; norm_num at c1
  have hπ := Real.pi_pos
  have sα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hαpos (by linarith)
  have sβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβpos (by linarith)
  have sα2 : Real.sin α ^ 2 = 15 / 64 := by
    have := Real.sin_sq_add_cos_sq α; rw [c0] at this; linarith
  have sβ2 : Real.sin β ^ 2 = 135 / 256 := by
    have := Real.sin_sq_add_cos_sq β; rw [c1] at this; linarith
  have sprod : Real.sin α * Real.sin β = 45 / 128 := by
    have hp : 0 < Real.sin α * Real.sin β := mul_pos sα sβ
    have h2 : (Real.sin α * Real.sin β) ^ 2 = (45 / 128) ^ 2 := by
      rw [mul_pow, sα2, sβ2]; norm_num
    nlinarith [h2, hp]
  have cγ : Real.cos (2 * α + β) = -1 / 4 := by
    rw [Real.cos_add, Real.cos_two_mul, Real.sin_two_mul, c0, c1]
    have : 2 * Real.sin α * (7 / 8) * Real.sin β = 2 * (7 / 8) * (Real.sin α * Real.sin β) := by ring
    rw [this, sprod]; norm_num
  have hγe : γ = 2 * α + β :=
    Real.injOn_cos b2 ⟨by linarith, by linarith⟩ (by rw [c2, cγ])
  refine ⟨by linarith, hγe, c0, c1, hα3, hβ3, hαpos, hβpos, sprod, sα2⟩

theorem t10_witness : ∃ (D : CongruentDissection 28) (α β a b c : ℝ), 3 * α + 2 * β = Real.pi ∧
    D.model.ThreeAlphaData α β a b c ∧ D.target.angleAt 0 = 2 * α ∧ D.target.angleAt 1 = β ∧
    D.target.angleAt 2 = α + β ∧ ¬ Triple3 (2 * α) β (α + β) α β (2 * α + β) ∧
    a = 2 ∧ b = 3 ∧ c = 4 := by
  obtain ⟨D0, ht, hm⟩ := Erdos634.BeesonThm11.beeson_thm11 2 28 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨τ, t1, t2, t3⟩ := ht
  obtain ⟨ρ, m1, m2, m3⟩ := hm
  -- model
  obtain ⟨s1, s2, s3⟩ := Erdos634.Geometry.GapE120Dis.sides_of_perm D0.model ρ
  have o0 : D0.model.oppLen (ρ 0) = 2 := by rw [← s1, m1]; norm_num
  have o1 : D0.model.oppLen (ρ 1) = 3 := by rw [← s2, dist_comm, m2]; norm_num
  have o2 : D0.model.oppLen (ρ 2) = 4 := by rw [← s3, m3]; norm_num
  obtain ⟨hrel, hγ, c0, c1, hα3, hβ3, hαpos, hβpos, sprod, sα2⟩ := tile234 D0.model ρ o0 o1 o2
  -- target: relabel so that opp 0 = 14, opp 1 = 12, opp 2 = 16
  obtain ⟨u1, u2, u3⟩ := Erdos634.Geometry.GapE120Dis.sides_of_perm D0.target τ
  have p0 : D0.target.oppLen (τ 0) = 12 := by rw [← u1, t1]; norm_num
  have p1 : D0.target.oppLen (τ 1) = 14 := by rw [← u2, dist_comm, t2]; norm_num
  have p2 : D0.target.oppLen (τ 2) = 16 := by rw [← u3, t3]; norm_num
  set π' : Equiv.Perm (Fin 3) := (Equiv.swap (0 : Fin 3) 1).trans τ with hπ'
  have e0 : π' 0 = τ 1 := by rw [hπ', Equiv.trans_apply]; rfl
  have e1 : π' 1 = τ 0 := by rw [hπ', Equiv.trans_apply]; rfl
  have e2 : π' 2 = τ 2 := by rw [hπ', Equiv.trans_apply]; rfl
  set D := relabelCD D0 π' with hD
  have q0 : D.target.oppLen 0 = 14 := by
    show (relabelTri D0.target π').oppLen 0 = 14
    rw [relabel_opp, e0, p1]
  have q1 : D.target.oppLen 1 = 12 := by
    show (relabelTri D0.target π').oppLen 1 = 12
    rw [relabel_opp, e1, p0]
  have q2 : D.target.oppLen 2 = 16 := by
    show (relabelTri D0.target π').oppLen 2 = 16
    rw [relabel_opp, e2, p2]
  have hmod : D.model = D0.model := rfl
  set α := D0.model.angleAt (ρ 0) with hα
  set β := D0.model.angleAt (ρ 1) with hβ
  have hπ := Real.pi_pos
  have bnd : ∀ x, 0 ≤ x → x < Real.pi / 3 → x ≤ Real.pi := fun x h0 h1 => by linarith
  have cα2 : Real.cos (2 * α) = 17 / 32 := by rw [Real.cos_two_mul, c0]; norm_num
  have cab : Real.cos (α + β) = 1 / 4 := by
    rw [Real.cos_add, c0, c1, sprod]; norm_num
  have a0 : D.target.angleAt 0 = 2 * α := by
    apply eq_of_cos' _ _ _ (by linarith) (by linarith)
    have := cos_s0 D.target (Equiv.refl _) (by simp [q1]) (by simp [q2])
    simp only [Equiv.refl_apply] at this
    rw [this, q0, q1, q2, cα2]; norm_num
  have a1 : D.target.angleAt 1 = β := by
    apply eq_of_cos' _ _ _ (by linarith) (by linarith)
    have := cos_s1 D.target (Equiv.refl _) (by simp [q0]) (by simp [q2])
    simp only [Equiv.refl_apply] at this
    rw [this, q0, q1, q2, c1]; norm_num
  have a2 : D.target.angleAt 2 = α + β := by
    apply eq_of_cos' _ _ _ (by linarith) (by linarith)
    have := cos_s2 D.target (Equiv.refl _) (by simp [q0]) (by simp [q1])
    simp only [Equiv.refl_apply] at this
    rw [this, q0, q1, q2, cab]; norm_num
  refine ⟨D, α, β, 2, 3, 4, hrel, ⟨ρ, rfl, o0, rfl, o1, ?_, o2⟩, a0, a1, a2, ?_, rfl, rfl, rfl⟩
  · rw [hmod]; exact hγ ▸ rfl
  · intro h
    unfold Triple3 at h
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
      linarith

/-- **T-T10 / T-T8 applied to a real object**: the printed necessary condition for the 28-tiling. -/
theorem t10_dis_applied :
    ∃ M K : ℕ, 0 < M ∧ M ^ 2 < 28 ∧ M ^ 2 + 28 = 2 * K ^ 2 ∧ 0 < K ∧ IsSquare (2 * (28 + M ^ 2)) := by
  obtain ⟨D, α, β, a, b, c, hrel, hd, hP0, hP1, hP2, hns, -, -, -⟩ := t10_witness
  obtain ⟨-, M, K, hM, -, hlt, hK, hKpos, -, -, hsq⟩ :=
    Erdos634.Draft.BeesonMap27c.t10_dis D hrel hd hP0 hP1 hP2 hns
  exact ⟨M, K, hM, hlt, hK, hKpos, hsq⟩

end Erdos634.Draft.BeesonMap28a

#print axioms Erdos634.Draft.BeesonMap28a.t10_witness
#print axioms Erdos634.Draft.BeesonMap28a.t10_dis_applied
