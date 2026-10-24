import Mathlib
import Erdos634.Draft.FluxFRow14Close
import Erdos634.Draft.BeesonMap27b
import Erdos634.Draft.BeesonMap25c
import Erdos634.Draft.BeesonH1UncColoring

/-!
# Beeson map, batch 27c: T-T10 and T-T8 (Beeson Theorems 10 and 8) from a real `CongruentDissection` of the triquadratic target `(2 alpha, beta, alpha + beta)`

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229v4, Lemma 27, Lemma 32, Theorems 1, 7, 8, 9, 10), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

`Row14.setupX` is `FluxFRow14Close.Row14.setup` with two extra outputs read off its own proof (side `X` opposite `2 alpha` equals `s (2 - s^2) Z`, and
`s = 2 sin(alpha/2)`); it is a verbatim copy otherwise (the original is left untouched).  With the Theorem 1 integer `M` (`thm1_h1unc`) identified with the
flux integer `S`, the tile rational (`t9`), and `BeesonMap25c.t10_i/t10_ii`, we get printed Theorem 10 (i), (ii) and printed Theorem 8 ("T rational and
`2(N + M^2)` is a perfect square") with NO hypotheses beyond the real dissection: the colour identity and the area identity that `BeesonMap25c.t10`
took as hypotheses are DERIVED here.
-/

open scoped Classical

namespace Erdos634.Geometry

variable {N : ℕ}

set_option maxHeartbeats 1000000 in
/-- **Row 14's Theorem 1 + law of sines + area.** -/
theorem Row14.setupX (D : CongruentDissection N) {α β a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (hrel : 3 * α + 2 * β = Real.pi)
    (h : D.model.ThreeAlphaData α β a b c)
    (hP0 : D.target.angleAt 0 = 2 * α) (hP1 : D.target.angleAt 1 = β)
    (hP2 : D.target.angleAt 2 = α + β) :
    ∃ (s : ℝ) (S : ℤ), 0 < s ∧ s < 1 ∧ 0 < c ∧ a = s * c ∧ b = (1 - s ^ 2) * c ∧
      D.target.oppLen 1 = (1 - s ^ 2) * D.target.oppLen 2 ∧
      (S : ℝ) * c = s * D.target.oppLen 2 ∧
      (N : ℝ) * s ^ 2 = (S : ℝ) ^ 2 * (2 - s ^ 2) ∧
      D.target.oppLen 0 = s * (2 - s ^ 2) * D.target.oppLen 2 ∧ s = 2 * Real.sin (α / 2) := by
  -- flux (χ₋, anchor 0)
  set anc := (D.target.leftUnit 0).angle with hancdef
  have e2α : ((2 * α : ℝ) : Real.Angle)
      = ((((-2 : ℤ) : ℝ) * Real.pi + ((4 : ℤ) : ℝ) * (α / 2 + Real.pi / 2) : ℝ) : Real.Angle) := by
    congr 1; push_cast; ring
  have eβ : ((β : ℝ) : Real.Angle)
      = ((((2 : ℤ) : ℝ) * Real.pi + ((-3 : ℤ) : ℝ) * (α / 2 + Real.pi / 2) : ℝ) : Real.Angle) := by
    congr 1; push_cast; linarith
  have eAB : ((α + β : ℝ) : Real.Angle)
      = ((((1 : ℤ) : ℝ) * Real.pi + ((-1 : ℤ) : ℝ) * (α / 2 + Real.pi / 2) : ℝ) : Real.Angle) := by
    congr 1; push_cast; linarith
  have htarget : ∀ k, ((D.target.angleAt k : ℝ) : Real.Angle) ∈ (chiAt α hα 1 anc).L := by
    intro k
    fin_cases k
    · show ((D.target.angleAt 0 : ℝ) : Real.Angle) ∈ _
      rw [hP0, e2α]; exact chiAt_mem _ _ _ _ _ _
    · show ((D.target.angleAt 1 : ℝ) : Real.Angle) ∈ _
      rw [hP1, eβ]; exact chiAt_mem _ _ _ _ _ _
    · show ((D.target.angleAt 2 : ℝ) : Real.Angle) ∈ _
      rw [hP2, eAB]; exact chiAt_mem _ _ _ _ _ _
  have hmodel : ∀ k, ((D.model.angleAt k : ℝ) : Real.Angle) ∈ (chiAt α hα 1 anc).L :=
    D.model.threeAlpha_angles_mem hα hrel h 1
  have hc2α : (chiAt α hα 1 anc).chi ((2 * α : ℝ) : Real.Angle) = 1 := by
    rw [e2α, chiAt_chi, if_pos (by decide)]
  have hcβ : (chiAt α hα 1 anc).chi ((β : ℝ) : Real.Angle) = -1 := by
    rw [eβ, chiAt_chi, if_neg (by decide)]
  have hcAB : (chiAt α hα 1 anc).chi ((α + β : ℝ) : Real.Angle) = 1 := by
    rw [eAB, chiAt_chi, if_pos (by decide)]
  have hPK : (chiAt α hα 1 anc).paperK D.target
      = -(D.target.oppLen 0 - D.target.oppLen 1 + D.target.oppLen 2) := by
    unfold GridChar.paperK
    rw [Fin.sum_univ_three, hP0, hP1, hP2, hc2α, hcβ, hcAB]
    ring
  have hMm : (chiAt α hα 1 anc).paperK D.model = a + b + c := by
    rw [← GridChar.tileValue_eq_paperK _ (chiAt_sq _ _ _ _) _ hmodel, chiAt_tileValue]
    exact threeAlpha_tileValue_minus D.model hα hrel h
  obtain ⟨S, -, -, hSe⟩ := D.triangle_boundary_anchor (chiAt α hα 1 anc)
    (chiAt_sq _ _ _ _) hmodel htarget 0 rfl
  have hchi2 : (chiAt α hα 1 anc).chi ((D.target.angleAt (0 + 2) : ℝ) : Real.Angle) = 1 := by
    rw [show (0 : Fin 3) + 2 = 2 from rfl, hP2, hcAB]
  rw [hMm, hchi2, hPK] at hSe
  -- law of sines
  obtain ⟨σ, h0, o0, h1, o1, h2, o2⟩ := h
  obtain ⟨tγ, tα, tβ, -⟩ := threeAlpha_sin_table hrel
  have ls1 := D.model.lawSin (σ 0) (σ 2)
  have ls2 := D.model.lawSin (σ 1) (σ 2)
  rw [h0, o2, h2, o0, tα, tγ] at ls1
  rw [h1, o2, h2, o1, tβ, tγ] at ls2
  have hαpos : 0 < α := h0 ▸ D.model.angleAt_pos' (σ 0)
  have hβpos : 0 < β := h1 ▸ D.model.angleAt_pos' (σ 1)
  have hπ := Real.pi_pos
  have hco : 0 < Real.cos (α / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hu0 : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hu1 : Real.sin (α / 2) < 1 / 2 := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hAB : Real.sin (α + β) = Real.cos (α / 2) := by
    rw [show α + β = Real.pi / 2 - α / 2 by linarith, Real.sin_pi_div_two_sub]
  have hcos : Real.cos α = 1 - 2 * Real.sin (α / 2) ^ 2 := by
    have e := Real.cos_two_mul (α / 2)
    rw [show 2 * (α / 2) = α by ring] at e
    have p := Real.sin_sq_add_cos_sq (α / 2)
    linear_combination e + 2 * p
  have h2α : Real.sin (2 * α) = 2 * Real.sin (α / 2) * Real.cos (α / 2) * (2 - 4 * Real.sin (α / 2) ^ 2) := by
    rw [Real.sin_two_mul, tα, hcos]; ring
  have lt0 := D.target.lawSin 0 2
  have lt1 := D.target.lawSin 1 2
  rw [hP0, hP2, h2α, hAB] at lt0
  rw [hP1, hP2, tβ, hAB] at lt1
  have hc : 0 < c := o2 ▸ D.model.oppLen_pos (σ 2)
  have hZ : 0 < D.target.oppLen 2 := D.target.oppLen_pos 2
  set u := Real.sin (α / 2) with hudef
  set co := Real.cos (α / 2) with hcodef
  set X := D.target.oppLen 0 with hXdef
  set Y := D.target.oppLen 1 with hYdef
  set Z := D.target.oppLen 2 with hZdef
  have ha : a = 2 * u * c :=
    mul_left_cancel₀ hco.ne' (by linear_combination (-1 : ℝ) * ls1)
  have hb : b = (1 - 4 * u ^ 2) * c :=
    mul_left_cancel₀ hco.ne' (by linear_combination (-1 : ℝ) * ls2)
  have hXZ : X = 2 * u * (2 - 4 * u ^ 2) * Z :=
    mul_left_cancel₀ hco.ne' (by linear_combination (-1 : ℝ) * lt0)
  have hYZ : Y = (1 - 4 * u ^ 2) * Z :=
    mul_left_cancel₀ hco.ne' (by linear_combination (-1 : ℝ) * lt1)
  set s := 2 * u with hsdef
  have hs0 : 0 < s := by linarith
  have hs1 : s < 1 := by linarith
  have hfac : 0 < 2 + s - s ^ 2 := by have : s * s < 1 * 1 := mul_lt_mul hs1 hs1.le hs0 zero_le_one; nlinarith [sq s]
  have hSZ : (S : ℝ) * c = s * Z := by
    have e : (2 + s - s ^ 2) * ((S : ℝ) * c - s * Z) = 0 := by
      rw [ha, hb, hXZ, hYZ] at hSe
      linear_combination hSe
    have := (mul_eq_zero.mp e).resolve_left hfac.ne'
    linarith
  -- area
  have hA := D.abs_detTri_target
  have hsq : Erdos634.AreaDet.detTri D.target ^ 2
      = (N : ℝ) ^ 2 * Erdos634.AreaDet.detTri D.model ^ 2 := by
    rw [← sq_abs (Erdos634.AreaDet.detTri D.target), hA, mul_pow, sq_abs]
  have hT := D.target.four_detTri_sq_symm
  have hMo := D.model.four_detTri_sq_symm
  rw [Tri.sum_pow_perm' D.model 2 σ, Tri.sum_pow_perm' D.model 4 σ, o0, o1, o2] at hMo
  rw [Fin.sum_univ_three, Fin.sum_univ_three, ← hXdef, ← hYdef, ← hZdef, hXZ, hYZ] at hT
  rw [ha, hb] at hMo
  have hG : 0 < s ^ 2 * (2 - s) * (1 - s) ^ 2 * (1 + s) ^ 2 * (2 + s) := by
    have e1 : 0 < (1 - s) ^ 2 := pow_pos (by linarith) 2
    have e2 : 0 < (1 + s) ^ 2 := pow_pos (by linarith) 2
    have e3 : 0 < s ^ 2 := pow_pos hs0 2
    have h1 : 0 < 2 - s := by linarith
    have h2 : 0 < 2 + s := by linarith
    exact mul_pos (mul_pos (mul_pos (mul_pos e3 h1) e1) e2) h2
  have key : (s ^ 2 * (2 - s) * (1 - s) ^ 2 * (1 + s) ^ 2 * (2 + s)) *
      ((Z ^ 2 * (2 - s ^ 2) - N * c ^ 2) * (Z ^ 2 * (2 - s ^ 2) + N * c ^ 2)) = 0 := by
    rw [hsdef] at hT hMo ⊢
    linear_combination (-1 : ℝ) * hT + (N : ℝ) ^ 2 * hMo + 4 * hsq
  have hsum : 0 < Z ^ 2 * (2 - s ^ 2) + N * c ^ 2 :=
    add_pos_of_pos_of_nonneg (mul_pos (pow_pos hZ 2) (by have := mul_lt_mul hs1 hs1.le hs0 zero_le_one; linarith [sq s]))
      (mul_nonneg (Nat.cast_nonneg N) (sq_nonneg c))
  have hArea : Z ^ 2 * (2 - s ^ 2) = N * c ^ 2 := by
    rcases mul_eq_zero.mp key with e | e
    · exact absurd e hG.ne'
    · rcases mul_eq_zero.mp e with e' | e'
      · linarith
      · exact absurd e' hsum.ne'
  have hfin : c ^ 2 * ((N : ℝ) * s ^ 2 - (S : ℝ) ^ 2 * (2 - s ^ 2)) = 0 := by
    linear_combination (-(s ^ 2)) * hArea - (2 - s ^ 2) * (s * Z + (S : ℝ) * c) * hSZ
  refine ⟨s, S, hs0, hs1, hc, ?_, ?_, ?_, hSZ, ?_, ?_, ?_⟩
  · rw [ha]
  · rw [hb]; ring
  · rw [hYZ]; ring
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hfin).resolve_left (pow_pos hc 2).ne')
  · have h4 : 4 * u ^ 2 = s ^ 2 := by rw [hsdef]; ring
    rw [hXZ, h4]
  · exact hsdef


end Erdos634.Geometry

namespace Erdos634.Draft.BeesonMap27c

open Erdos634.Geometry Erdos634.BeesonColoring

/-- **Beeson Theorem 10 (i), (ii) and Theorem 8, for a real dissection (`T-T10`, `T-T8`).**  `3 alpha + 2 beta = pi`, tile `ThreeAlphaData`, the target has
angles `(2 alpha, beta, alpha + beta)` at its vertices `0, 1, 2` (sides `X, Y, Z` opposite), and is not similar to the tile (`hns`: the triple
`(2 alpha, beta, alpha + beta)` is not a permutation of `(alpha, beta, 2 alpha + beta)`).  Then, with `M` the Theorem 1 colouring number
(`M (a+b+c) = X - Y + Z`): the tile is rational, `M^2 < N`, `M^2 + N = 2 K^2` with `s = M / K` for a positive integer `K`, the squarefree part of `N`
has all prime factors `2` or `+-1 (mod 8)`, and `2 (N + M^2)` is a perfect square. -/
theorem t10_dis (D : CongruentDissection N) {α β a b c : ℝ} (hrel : 3 * α + 2 * β = Real.pi)
    (hd : D.model.ThreeAlphaData α β a b c)
    (hP0 : D.target.angleAt 0 = 2 * α) (hP1 : D.target.angleAt 1 = β) (hP2 : D.target.angleAt 2 = α + β)
    (hns : ¬ Triple3 (2 * α) β (α + β) α β (2 * α + β)) :
    (∃ s : ℚ, a = (s : ℝ) * c ∧ b = (1 - (s : ℝ) ^ 2) * c) ∧
    ∃ M K : ℕ, 0 < M ∧ (M : ℝ) * (a + b + c) = D.target.oppLen 0 - D.target.oppLen 1 + D.target.oppLen 2 ∧
      M ^ 2 < N ∧ M ^ 2 + N = 2 * K ^ 2 ∧ 0 < K ∧ 2 * Real.sin (α / 2) = (M : ℝ) / K ∧
      (∃ sq t : ℕ, Squarefree sq ∧ N = sq * t ^ 2 ∧ ∀ p : ℕ, p.Prime → p ∣ sq → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 7) ∧
      IsSquare (2 * (N + M ^ 2)) := by
  have hns' : ¬ Triple3 (D.target.angleAt 0) (D.target.angleAt 1) (D.target.angleAt 2) α β (2 * α + β) := by
    rw [hP0, hP1, hP2]; exact hns
  have hα := Erdos634.BeesonH1.lemma1_unconditional D hrel hd hns'
  obtain ⟨s, S, hs0, hs1, hc, has, hbs, hYZ, hSZ, hNs, hXZ, hsu⟩ := Row14.setupX D hα hrel hd hP0 hP1 hP2
  obtain ⟨M', hM'0, hM'⟩ := (thm1_h1unc D hrel hd hns').2.2.2.2 ⟨hP0, hP1, hP2⟩
  have hrat := Erdos634.Draft.BeesonMap27b.t9 D hrel hd hns'
  obtain ⟨r, hr1, hr2⟩ := hrat
  -- M' = S
  have hMS : (M' : ℝ) = S := by
    have e : ((M' : ℝ) - S) * (c * (2 + s - s ^ 2)) = 0 := by
      rw [has, hbs, hXZ, hYZ] at hM'
      linear_combination hM' - (2 + s - s ^ 2) * hSZ
    have hfac : 0 < 2 + s - s ^ 2 := by nlinarith
    have := (mul_eq_zero.mp e).resolve_right (mul_pos hc hfac).ne'
    linarith
  have hsr : s = (r : ℝ) := by
    have : s * c = (r : ℝ) * c := has.symm.trans hr1
    exact mul_right_cancel₀ hc.ne' this
  have hSpos : (0 : ℤ) < S := by
    have : (0 : ℝ) < S := hMS ▸ (by exact_mod_cast hM'0)
    exact_mod_cast this
  obtain ⟨M, hM⟩ : ∃ M : ℕ, (M : ℤ) = S := ⟨S.toNat, Int.toNat_of_nonneg hSpos.le⟩
  have hMpos : 0 < M := by omega
  have hMR : (M : ℝ) = S := by exact_mod_cast hM
  have hidq : (r : ℚ) ^ 2 * ((M : ℚ) ^ 2 + N) = 2 * (M : ℚ) ^ 2 := by
    have : (r : ℝ) ^ 2 * (((M : ℝ)) ^ 2 + N) = 2 * (M : ℝ) ^ 2 := by
      rw [← hsr, hMR]; linear_combination hNs
    exact_mod_cast this
  have hr0 : 0 < r := by exact_mod_cast (hsr ▸ hs0 : (0 : ℝ) < r)
  have hr1' : r < 1 := by
    have : (r : ℝ) < 1 := hsr ▸ hs1
    exact_mod_cast this
  obtain ⟨hlt, K, hK0, hK, hrK⟩ := Erdos634.Draft.BeesonMap25c.t10_i hMpos hr0 hr1' hidq
  have hN0 : 0 < N := by nlinarith [pow_pos hMpos 2]
  refine ⟨⟨r, hr1, hr2⟩, M, K, hMpos, ?_, hlt, hK, hK0, ?_, Erdos634.Draft.BeesonMap25c.t10_ii hN0 hK, ?_⟩
  · rw [hMR, ← hMS]; exact hM'
  · rw [← hsu, hsr, hrK]; push_cast; rfl
  · exact ⟨2 * K, by rw [show 2 * (N + M ^ 2) = 4 * K ^ 2 by omega]; ring⟩

end Erdos634.Draft.BeesonMap27c

#print axioms Erdos634.Draft.BeesonMap27c.t10_dis
