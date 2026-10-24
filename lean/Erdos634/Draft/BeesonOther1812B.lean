import Mathlib
import Erdos634.Draft.BeesonOther1812A
import Erdos634.Draft.BeesonIsoArith

/-!
# Beeson, "Tiling an Equilateral Triangle" (arXiv 1812.07014 v3): Theorem 2 (i) and Theorem 5

NOTE, UNAUDITED.  Credit: Beeson (statements and printed proofs), Laczkovich (rationality of the tile, hypothesis only), Zhang, Beeson-Rosu,
Paliy; the 1440 and 1944 tilings are Herdt's.  Formalization debt, not progress on the /goal outcomes.

* `thm2_i`: for a tile with angles `(alpha, beta, pi/3)`, `alpha + beta = 2 pi/3`, sides `(sin alpha, sin beta, sqrt 3/2)`, coloring equation
  `M (a+b+c) = 3 X` and area equation `X^2 = N a b` (the HYPOTHESES, outputs of Thm 1 and of the area count; compare `BeesonOther1812A.TileData`),
  `zeta = e^{i alpha}` satisfies the printed quadratic over `Q(i sqrt 3)`.  Proof: the quartic `zeta^2 (X^2 - N a b)` factors as
  `(1/24) Q(zeta) (zeta+1)(zeta - e^{-i pi/3})` modulo `zeta zeta^{-1} = 1`, `i^2 = -1`, `(sqrt 3)^2 = 3` (cofactors computed by machine, checked by
  `linear_combination`), and the two linear factors are nonzero because `Im zeta = sin alpha > 0`.  The printed constant term `+2 M^2 - 6 N` is
  `2M^2 - 6N` (not `2(M^2 - 6N)`).  Checked numerically on Herdt 1440 (tile (5,8,7), M = 36) and 1944 (tile (3,8,7)).
* `thm5_cross`: two `TileData` tilings with the same shape `(a+b)/c` satisfy `N J^2 = K M^2`; `thm5_squarefree`: hence `N` and `K` have the same squarefree
  part.  Printed slips (PRINTED_ISSUES): the proof says "Hence `J^2 N = M^2 N`" (should be `M^2 K`) and "M and N have the same square-free part" (should be
  N and K); the statement says "beta not a rational multiple of `pi/3`" while the setting of Thm 2 says `pi`.  The step "same sign taken for both" is
  unnecessary: only the symmetric sum `a/c + b/c = (3N+M^2)/(3N-M^2)` is used, so tile labelling is irrelevant.
* Witness for Thm 5: Herdt 1440 (tile (5,8,7), M = 36) and its 4-fold subdivision (tile (5/2,4,7/2), N = 5760, coloring number 72 forced by the coloring
  equation; the arithmetic witnesses are TileData instances, not a claim about the actual colouring).
-/

open Real
open Erdos634.Draft.BeesonOther1812A

namespace Erdos634.Draft.BeesonOther1812B

/-- Pure algebra of Thm 2 (i). -/
lemma quad_core (z w I s N M A B Xc : ℂ) (hzw : z * w = 1) (hI : I ^ 2 = -1) (hs : s ^ 2 = 3)
    (hA : A = (z - w) * (-I) / 2) (hB : B = s / 2 * (z + w) / 2 + 1 / 2 * (z - w) * (-I) / 2)
    (hX : Xc = M / 3 * (A + B + s / 2)) (harea : Xc ^ 2 = N * A * B)
    (h1 : z + 1 ≠ 0) (h2 : z - (1 / 2 - I * s / 2) ≠ 0) :
    (M ^ 2 * (-I * s - 1) + N * (3 * I * s + 3)) * z ^ 2 + (M ^ 2 * (-I * s + 1) + N * (-3 * I * s + 3)) * z
      + (2 * M ^ 2 - 6 * N) = 0 := by
  subst hA hB hX
  have key : ((M ^ 2 * (-I * s - 1) + N * (3 * I * s + 3)) * z ^ 2 + (M ^ 2 * (-I * s + 1) + N * (-3 * I * s + 3)) * z
      + (2 * M ^ 2 - 6 * N)) * (z + 1) * (z - (1 / 2 - I * s / 2)) = 0 := by
    linear_combination (24 * z ^ 2) * harea
      + (-3*M^2*I^2*w*z/2 + 3*M^2*I^2*z^2 - 3*M^2*I^2/2 - M^2*I*s*w*z - 2*M^2*I*s*z - M^2*I*s - M^2*s^2*w*z/6
          - M^2*s^2*z^2/3 - 2*M^2*s^2*z/3 - M^2*s^2/6 + 3*N*I^2*w*z - 6*N*I^2*z^2 + 3*N*I^2 + 3*N*I*s*w*z + 3*N*I*s) * hzw
      + (-M^2*s^2*z^3/2 - M^2*s^2*z^2 - M^2*s^2*z/2 - 3*M^2*z^4/2 + 3*M^2*z^2 - 3*M^2/2 + 3*N*s^2*z^3/2
          - 3*N*s^2*z/2 + 3*N*z^4 - 6*N*z^2 + 3*N) * hI
      + (-M^2*z^4/6 - M^2*z^3/6 - M^2*z/6 - M^2/6 - 3*N*z^3/2 + 3*N*z/2) * hs
  rcases mul_eq_zero.mp key with h | h
  · rcases mul_eq_zero.mp h with h' | h'
    · exact h'
    · exact absurd h' h1
  · exact absurd h h2

/-- **Theorem 2 (i)** (given the coloring equation and the area equation). -/
theorem thm2_i {α β N M X : ℝ} (hα : 0 < α) (hα2 : α < 2 * π / 3) (hs : α + β = 2 * π / 3)
    (hcol : M * (sin α + sin β + √3 / 2) = 3 * X) (harea : X ^ 2 = N * sin α * sin β) :
    ((M : ℂ) ^ 2 * (-Complex.I * ((√3 : ℝ) : ℂ) - 1) + N * (3 * Complex.I * ((√3 : ℝ) : ℂ) + 3))
        * ((cos α : ℂ) + (sin α : ℂ) * Complex.I) ^ 2
      + ((M : ℂ) ^ 2 * (-Complex.I * ((√3 : ℝ) : ℂ) + 1) + N * (-3 * Complex.I * ((√3 : ℝ) : ℂ) + 3))
        * ((cos α : ℂ) + (sin α : ℂ) * Complex.I) + (2 * (M : ℂ) ^ 2 - 6 * N) = 0 := by
  have hsin : 0 < sin α := sin_pos_of_pos_of_lt_pi hα (by linarith [pi_pos])
  have h3 : (0 : ℝ) < √3 := by positivity
  have e1 : sin (2 * π / 3) = √3 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]
  have e2 : cos (2 * π / 3) = -1 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]; norm_num
  have hβ : sin β = √3 / 2 * cos α + 1 / 2 * sin α := by
    have : β = 2 * π / 3 - α := by linarith
    rw [this, sin_sub, e1, e2]; ring
  have hs2 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  set z : ℂ := (cos α : ℂ) + (sin α : ℂ) * Complex.I with hz
  set w : ℂ := (cos α : ℂ) - (sin α : ℂ) * Complex.I with hw
  have hzw : z * w = 1 := by
    have : (cos α : ℂ) ^ 2 + (sin α : ℂ) ^ 2 = 1 := by exact_mod_cast cos_sq_add_sin_sq α
    rw [hz, hw]; linear_combination this - (sin α : ℂ) ^ 2 * hI
  have hA : (sin α : ℂ) = (z - w) * (-Complex.I) / 2 := by
    rw [hz, hw]; linear_combination (sin α : ℂ) * hI
  have hB : (sin β : ℂ) = ((√3 : ℝ) : ℂ) / 2 * (z + w) / 2 + 1 / 2 * (z - w) * (-Complex.I) / 2 := by
    rw [hβ]; simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]; rw [hz, hw]
    linear_combination ((sin α : ℂ) / 2) * hI
  have hX : (X : ℂ) = (M : ℂ) / 3 * ((sin α : ℂ) + (sin β : ℂ) + ((√3 : ℝ) : ℂ) / 2) := by
    have h := congrArg (fun r : ℝ => (r : ℂ)) hcol
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at h
    linear_combination (-1 / 3 : ℂ) * h
  have har : (X : ℂ) ^ 2 = (N : ℂ) * (sin α : ℂ) * (sin β : ℂ) := by exact_mod_cast harea
  have him : z.im = sin α := by
    rw [hz]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re, Complex.I_im]
    ring
  have h1 : z + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp only [Complex.add_im, Complex.one_im, Complex.zero_im, him] at this
    linarith
  have h2 : z - (1 / 2 - Complex.I * ((√3 : ℝ) : ℂ) / 2) ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    have := congrArg Complex.im h
    rw [him] at this
    simp at this
    linarith
  exact quad_core z w Complex.I ((√3 : ℝ) : ℂ) N M (sin α) (sin β) X hzw hI hs2 hA hB hX har h1 h2

/-! ### Theorem 5 -/

lemma sum_ratio {a b c N M X : ℝ} (h : TileData a b c N M X) :
    (a + b) / c = (3 * N + M ^ 2) / (3 * N - M ^ 2) := by
  have hD := h.D_pos
  have k := h.key
  have hc := h.hc
  rw [div_eq_div_iff hc.ne' hD.ne']
  linarith

/-- **Theorem 5, cross-multiplied form**: two tilings by tiles of the same shape (`(a+b)/c = (a'+b')/c'`) have `N J^2 = K M^2`. -/
theorem thm5_cross {a b c N M X a' b' c' K J Y : ℝ} (h : TileData a b c N M X) (h' : TileData a' b' c' K J Y)
    (hshape : (a + b) / c = (a' + b') / c') : N * J ^ 2 = K * M ^ 2 := by
  rw [sum_ratio h, sum_ratio h'] at hshape
  have hD := h.D_pos
  have hD' := h'.D_pos
  rw [div_eq_div_iff hD.ne' hD'.ne'] at hshape
  nlinarith [hshape]

/-- Naturals with `N J^2 = K M^2` have the same squarefree part. -/
theorem sameSqfree {N K M J : ℕ} (hN : 0 < N) (hK : 0 < K) (hM : 0 < M) (hJ : 0 < J) (h : N * J ^ 2 = K * M ^ 2) :
    ∃ s u v : ℕ, Squarefree s ∧ 0 < s ∧ N = u ^ 2 * s ∧ K = v ^ 2 * s := by
  obtain ⟨s, u, hs0, hu0, hu, hsq⟩ := Nat.sq_mul_squarefree_of_pos hN
  obtain ⟨t, v, ht0, hv0, hv, htq⟩ := Nat.sq_mul_squarefree_of_pos hK
  subst hu hv
  have e : s * (u * J) ^ 2 = t * (v * M) ^ 2 := by
    have : (u ^ 2 * s) * J ^ 2 = (v ^ 2 * t) * M ^ 2 := h
    nlinarith [this]
  have e2 : (s * t) * (u * J) ^ 2 = (t * (v * M)) ^ 2 := by
    calc (s * t) * (u * J) ^ 2 = t * (s * (u * J) ^ 2) := by ring
      _ = t * (t * (v * M) ^ 2) := by rw [e]
      _ = (t * (v * M)) ^ 2 := by ring
  have hdvd : (u * J) ^ 2 ∣ (t * (v * M)) ^ 2 := ⟨s * t, by rw [← e2]; ring⟩
  obtain ⟨k, hk⟩ := (Nat.pow_dvd_pow_iff (by norm_num)).mp hdvd
  have hpos : 0 < (u * J) ^ 2 := by positivity
  have hst : s * t = k ^ 2 := by
    have : (u * J) ^ 2 * (s * t) = (u * J) ^ 2 * k ^ 2 := by
      calc (u * J) ^ 2 * (s * t) = (s * t) * (u * J) ^ 2 := by ring
        _ = (t * (v * M)) ^ 2 := e2
        _ = ((u * J) * k) ^ 2 := by rw [hk]
        _ = (u * J) ^ 2 * k ^ 2 := by ring
    exact Nat.eq_of_mul_eq_mul_left hpos this
  have hst' : s = t := Erdos634.Draft.BeesonIsoArith.sqfree_eq_of_mul_square hsq htq hst hs0 ht0
  subst hst'
  exact ⟨s, u, v, hsq, hs0, rfl, rfl⟩

/-! ### witnesses -/

/-- The 4-fold subdivision of Herdt's 1440-tiling: tile `(5/2, 4, 7/2)`, `N = 5760`, `M = 72`, `X = 240`. -/
theorem witness5760 : TileData (5 / 2 : ℝ) 4 (7 / 2) 5760 72 240 where
  ha := by norm_num
  hb := by norm_num
  hc := by norm_num
  hN := by norm_num
  hM := by norm_num
  hlaw := by norm_num
  hab := by norm_num
  hcol := by norm_num
  harea := by norm_num

/-- Thm 5 on the pair (1440, 5760): same shape, `N J^2 = K M^2`. -/
theorem thm5_pair : (1440 : ℝ) * 72 ^ 2 = 5760 * 36 ^ 2 :=
  thm5_cross witness1440 witness5760 (by norm_num)

theorem thm5_pair_sqfree : ∃ s u v : ℕ, Squarefree s ∧ 0 < s ∧ 1440 = u ^ 2 * s ∧ 5760 = v ^ 2 * s :=
  sameSqfree (N := 1440) (K := 5760) (M := 36) (J := 72) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Control: Thm 2 (i) on Herdt's 1440 tile `(5,8,7)`, `M = 36`: `alpha = arccos (11/14)` (the angle opposite the side 5). -/
theorem thm2_i_witness1440 : ∃ α β N M X : ℝ, 0 < α ∧ α < 2 * π / 3 ∧ α + β = 2 * π / 3 ∧
    M * (sin α + sin β + √3 / 2) = 3 * X ∧ X ^ 2 = N * sin α * sin β ∧ N = 1440 ∧ M = 36 := by
  have hlt : arccos (11 / 14 : ℝ) < π / 3 := by
    have : arccos (1 / 2 : ℝ) = π / 3 := by
      rw [← Real.cos_pi_div_three, Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    rw [← this]
    exact Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
  have hpos : 0 < arccos (11 / 14 : ℝ) := Real.arccos_pos.mpr (by norm_num)
  have hsa : sin (arccos (11 / 14 : ℝ)) = 5 * √3 / 14 := by
    rw [Real.sin_arccos]
    have : (1 : ℝ) - (11 / 14) ^ 2 = (5 * √3 / 14) ^ 2 := by
      have h3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith [h3]
    rw [this]; exact Real.sqrt_sq (by positivity)
  have hca : cos (arccos (11 / 14 : ℝ)) = 11 / 14 := Real.cos_arccos (by norm_num) (by norm_num)
  have h3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have e1 : sin (2 * π / 3) = √3 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]
  have e2 : cos (2 * π / 3) = -1 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]; norm_num
  have hsb : sin (2 * π / 3 - arccos (11 / 14 : ℝ)) = 4 * √3 / 7 := by
    rw [sin_sub, e1, e2, hsa, hca]; ring
  refine ⟨arccos (11 / 14), 2 * π / 3 - arccos (11 / 14), 1440, 36, 120 * √3 / 7, hpos, by linarith, by ring, ?_, ?_, rfl, rfl⟩
  · rw [hsa, hsb]; ring
  · rw [hsa, hsb]; nlinarith [h3]

#print axioms thm2_i
#print axioms sameSqfree
#print axioms thm5_cross
#print axioms thm5_pair
#print axioms thm5_pair_sqfree
#print axioms thm2_i_witness1440

end Erdos634.Draft.BeesonOther1812B
