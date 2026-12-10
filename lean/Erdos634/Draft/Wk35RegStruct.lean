import Erdos634.Draft.Wk35FanA
import Erdos634.Draft.LaczFormal9z4

/-!
# Wk35RegStruct: a regular `M`-gon (`ConvPoly M`, equal sides, equal angles) is a fan configuration

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012), Theorem 2.1 (vii)); the edge-step algebra follows `Laczkovich9z3.step_alg`.

`reg_struct`: if all sides and all interior angles of `P : ConvPoly M` are equal, there are `o, w` with `|w| > 0` and
`P.v k = o + Rot(k · 2π/M) w` for every vertex.  Proof: the edge `e_{j+1}` is the rotation of `e_j` by `d = 2π/M`
(`rot_step`: equal lengths, inner product `|e|² cos d`, positive cross product), and `w = (Rot(d) - I)⁻¹ e_0`.
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.LaczFormal.Thm21 Erdos634.Laczkovich9z3

namespace Erdos634.Draft.Wk35

/-- **One rotation step.**  `f` has the same length as `e`, inner product `|e|² cos d` and positive cross product with `e`: `f = Rot(d) e`. -/
theorem rot_step {e0 e1 f0 f1 s2 c s : ℝ} (hs2 : 0 < s2) (hc : c ^ 2 + s ^ 2 = 1) (hsp : 0 < s)
    (hn : e0 ^ 2 + e1 ^ 2 = s2) (hn' : f0 ^ 2 + f1 ^ 2 = s2) (hdot : e0 * f0 + e1 * f1 = s2 * c)
    (hcr : 0 < e0 * f1 - e1 * f0) : f0 = c * e0 - s * e1 ∧ f1 = s * e0 + c * e1 := by
  have lag : (e0 * f1 - e1 * f0) ^ 2 = (e0 ^ 2 + e1 ^ 2) * (f0 ^ 2 + f1 ^ 2) - (e0 * f0 + e1 * f1) ^ 2 := by ring
  rw [hn, hn', hdot] at lag
  have h2 : (e0 * f1 - e1 * f0) ^ 2 = (s2 * s) ^ 2 := by
    rw [lag]; have : s ^ 2 = 1 - c ^ 2 := by linarith
    calc s2 * s2 - (s2 * c) ^ 2 = s2 ^ 2 * (1 - c ^ 2) := by ring
      _ = (s2 * s) ^ 2 := by rw [← this]; ring
  have hcr' : e0 * f1 - e1 * f0 = s2 * s := by
    have hp : 0 < s2 * s := mul_pos hs2 hsp
    have : (e0 * f1 - e1 * f0 - s2 * s) * (e0 * f1 - e1 * f0 + s2 * s) = 0 := by linear_combination h2
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have k0 : s2 * f0 = s2 * (c * e0 - s * e1) := by
    have : (e0 ^ 2 + e1 ^ 2) * f0 = e0 * (e0 * f0 + e1 * f1) - e1 * (e0 * f1 - e1 * f0) := by ring
    rw [hn, hdot, hcr'] at this
    linear_combination this
  have k1 : s2 * f1 = s2 * (s * e0 + c * e1) := by
    have : (e0 ^ 2 + e1 ^ 2) * f1 = e1 * (e0 * f0 + e1 * f1) + e0 * (e0 * f1 - e1 * f0) := by ring
    rw [hn, hdot, hcr'] at this
    linear_combination this
  exact ⟨mul_left_cancel₀ hs2.ne' k0, mul_left_cancel₀ hs2.ne' k1⟩

section poly
variable {M : ℕ} [NeZero M]

theorem val_succ (hM : 3 ≤ M) (j : Fin M) :
    ((j + 1 : Fin M).val = j.val + 1 ∧ j.val + 1 < M) ∨ ((j + 1 : Fin M).val = 0 ∧ j.val + 1 = M) := by
  have h1 : ((1 : Fin M) : ℕ) = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have e : (j + 1 : Fin M).val = (j.val + 1) % M := by rw [Fin.val_add, h1]
  rcases Nat.lt_or_ge (j.val + 1) M with h | h
  · left; refine ⟨?_, h⟩; rw [e, Nat.mod_eq_of_lt h]
  · right
    have hj := j.isLt
    have hM' : j.val + 1 = M := by omega
    refine ⟨?_, hM'⟩
    rw [e, hM', Nat.mod_self]

/-- rotation by `((j+1).val) d` equals rotation by `(j.val + 1) d` (the wrap-around is a full turn). -/
theorem cs_succ (hM : 3 ≤ M) (j : Fin M) :
    Real.cos (((j + 1 : Fin M).val : ℝ) * dd M) = Real.cos (((j.val : ℝ) + 1) * dd M) ∧
    Real.sin (((j + 1 : Fin M).val : ℝ) * dd M) = Real.sin (((j.val : ℝ) + 1) * dd M) := by
  rcases val_succ hM j with ⟨h, -⟩ | ⟨h, h'⟩
  · rw [h]; push_cast; exact ⟨rfl, rfl⟩
  · have hMd := dd_mul_M M (by omega)
    have e : ((j.val : ℝ) + 1) * dd M = 2 * Real.pi := by
      have : ((j.val : ℝ) + 1) = M := by exact_mod_cast h'
      rw [this]; exact hMd
    rw [h, e]; simp

theorem dd_cos_sin (hM : 3 ≤ M) : Real.cos (dd M) ^ 2 + Real.sin (dd M) ^ 2 = 1 ∧ 0 < Real.sin (dd M) :=
  ⟨by rw [add_comm]; exact Real.sin_sq_add_cos_sq _, sin_dd_pos M hM⟩

/-- the edge `e_{j+1}` is the rotation by `2π/M` of `e_j`. -/
theorem edge_rot (P : ConvPoly M) (hs : ∀ i, P.side i = P.side 0) (ha : ∀ i, P.angle i = P.angle 0) (j : Fin M) :
    E0 P (j + 1) = Real.cos (dd M) * E0 P j - Real.sin (dd M) * E1 P j ∧
    E1 P (j + 1) = Real.sin (dd M) * E0 P j + Real.cos (dd M) * E1 P j := by
  have hM := P.three_le
  have hA := Erdos634.Laczkovich9z4.angle_const P (P.angle 0) ha
  have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hcastM : (((M - 2 : ℕ) : ℝ)) = (M : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hAeq : P.angle (j + 1) = Real.pi - dd M := by
    rw [ha, hA, hcastM]; unfold dd; field_simp
  have hcc := cos_corner P j
  rw [hAeq, Real.cos_pi_sub, hs j, hs (j + 1)] at hcc
  have hsq0 := side_sq P j
  have hsq1 := side_sq P (j + 1)
  rw [hs j] at hsq0
  rw [hs (j + 1)] at hsq1
  have hpos := side_pos P 0
  have hcr := cross_pos P j
  obtain ⟨hcs, hsin⟩ := dd_cos_sin hM
  exact rot_step (e0 := E0 P j) (e1 := E1 P j) (f0 := E0 P (j + 1)) (f1 := E1 P (j + 1)) (s2 := P.side 0 ^ 2)
    (c := Real.cos (dd M)) (s := Real.sin (dd M)) (by positivity) hcs hsin hsq0.symm hsq1.symm
    (by nlinarith [hcc]) hcr

end poly

section regstruct
variable {M : ℕ} [NeZero M]

/-- **A regular `M`-gon is a fan configuration**: `P.v k = o + Rot(k · 2π/M) w`. -/
theorem reg_struct (P : ConvPoly M) (hs : ∀ i, P.side i = P.side 0) (ha : ∀ i, P.angle i = P.angle 0) :
    ∃ o0 o1 w0 w1 : ℝ, 0 < w0 ^ 2 + w1 ^ 2 ∧
      ∀ k : Fin M, P.v k = mkPt (FX M o0 w0 w1 k.val) (FY M o1 w0 w1 k.val) := by
  have hM := P.three_le
  have hM0 : 0 < M := by omega
  obtain ⟨hcs, hsin⟩ := dd_cos_sin hM
  set c := Real.cos (dd M) with hcdef
  set s := Real.sin (dd M) with hsdef
  set d := dd M with hd
  have hc1 : c < 1 := by nlinarith [sq_nonneg s, sq_pos_of_pos hsin]
  have hΔ : 0 < 2 - 2 * c := by linarith
  -- the rotation of the edges
  have hE : ∀ j : Fin M, E0 P j = Real.cos (j.val * d) * E0 P 0 - Real.sin (j.val * d) * E1 P 0 ∧
      E1 P j = Real.sin (j.val * d) * E0 P 0 + Real.cos (j.val * d) * E1 P 0 := by
    refine fin_ind hM _ ?_ ?_
    · simp
    · intro j hj
      obtain ⟨r0, r1⟩ := edge_rot P hs ha j
      obtain ⟨cj, sj⟩ := cs_succ hM j
      rw [cj, sj, r0, r1, hj.1, hj.2]
      have ea : Real.cos (((j.val : ℝ) + 1) * d) = Real.cos (j.val * d) * c - Real.sin (j.val * d) * s := by
        rw [add_mul, one_mul, Real.cos_add]
      have eb : Real.sin (((j.val : ℝ) + 1) * d) = Real.sin (j.val * d) * c + Real.cos (j.val * d) * s := by
        rw [add_mul, one_mul, Real.sin_add]
      rw [ea, eb]
      constructor <;> ring
  -- the centre
  set e0 := E0 P 0 with he0
  set e1 := E1 P 0 with he1
  have he_pos : 0 < e0 ^ 2 + e1 ^ 2 := by
    have := side_sq P 0
    have hp := side_pos P 0
    rw [he0, he1, ← this]; positivity
  obtain ⟨w0, hw0⟩ : ∃ w0 : ℝ, w0 = ((c - 1) * e0 + s * e1) / (2 - 2 * c) := ⟨_, rfl⟩
  obtain ⟨w1, hw1⟩ : ∃ w1 : ℝ, w1 = (-s * e0 + (c - 1) * e1) / (2 - 2 * c) := ⟨_, rfl⟩
  have hΔne : (2 - 2 * c) ≠ 0 := hΔ.ne'
  have r0 : (c - 1) * w0 - s * w1 = e0 := by
    have : (c - 1) * w0 - s * w1 =
        ((c - 1) * ((c - 1) * e0 + s * e1) - s * (-s * e0 + (c - 1) * e1)) / (2 - 2 * c) := by
      rw [hw0, hw1]; ring
    rw [this, div_eq_iff hΔne]
    linear_combination e0 * hcs
  have r1 : s * w0 + (c - 1) * w1 = e1 := by
    have : s * w0 + (c - 1) * w1 =
        (s * ((c - 1) * e0 + s * e1) + (c - 1) * (-s * e0 + (c - 1) * e1)) / (2 - 2 * c) := by
      rw [hw0, hw1]; ring
    rw [this, div_eq_iff hΔne]
    linear_combination e1 * hcs
  have hwpos : 0 < w0 ^ 2 + w1 ^ 2 := by
    by_contra hcon
    have h0 : w0 = 0 := by nlinarith [sq_nonneg w0, sq_nonneg w1]
    have h1 : w1 = 0 := by nlinarith [sq_nonneg w0, sq_nonneg w1]
    rw [h0, h1] at r0 r1
    have : e0 = 0 := by linarith
    have : e1 = 0 := by linarith
    nlinarith
  refine ⟨P.v 0 0 - w0, P.v 0 1 - w1, w0, w1, hwpos, ?_⟩
  have hpos : ∀ j : Fin M,
      P.v j 0 = (P.v 0 0 - w0) + Real.cos (j.val * d) * w0 - Real.sin (j.val * d) * w1 ∧
      P.v j 1 = (P.v 0 1 - w1) + Real.sin (j.val * d) * w0 + Real.cos (j.val * d) * w1 := by
    refine fin_ind hM _ ?_ ?_
    · simp
    · intro j hj
      obtain ⟨cj, sj⟩ := cs_succ hM j
      have eE := hE j
      have u0 : P.v (j + 1) 0 = P.v j 0 + E0 P j := by unfold E0; ring
      have u1 : P.v (j + 1) 1 = P.v j 1 + E1 P j := by unfold E1; ring
      rw [cj, sj, u0, u1, hj.1, hj.2, eE.1, eE.2, ← r0, ← r1]
      have ea : Real.cos (((j.val : ℝ) + 1) * d) = Real.cos (j.val * d) * c - Real.sin (j.val * d) * s := by
        rw [add_mul, one_mul, Real.cos_add]
      have eb : Real.sin (((j.val : ℝ) + 1) * d) = Real.sin (j.val * d) * c + Real.cos (j.val * d) * s := by
        rw [add_mul, one_mul, Real.sin_add]
      rw [ea, eb]
      constructor <;> ring
  intro k
  ext i
  fin_cases i
  · show P.v k 0 = _
    rw [(hpos k).1]; simp [FX, QX, mkPt_zero, hd]
  · show P.v k 1 = _
    rw [(hpos k).2]; simp [FY, QY, mkPt_one, hd]

end regstruct

end Erdos634.Draft.Wk35
