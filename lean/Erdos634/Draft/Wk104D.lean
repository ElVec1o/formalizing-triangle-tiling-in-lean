import Mathlib

/-!
# Wk104D: `Q(cos 2π/n)` has only real embeddings; weak approximation; positive Foster coordinates, 2026-12-01

NOTE, UNAUDITED beyond the build.  Standard algebraic number theory (weak approximation at the real places); no claim of novelty.  Used for the
omitted details of M. Laczkovich, DCG 19 (1998), Theorem 2.

For `γ = cos (2π/n)`, `5 <= n`: `KK n = Q[X]/(minpoly γ)`, `d` its degree.  There are `d` distinct real roots `rt j` (one equal to `γ`), all in `(-1,1)`.
`foster`: if `r_i ∈ KK` satisfy `φ_j (r_i + root) > 0` at every other place and `φ_{j0} r_i > 0` at the given one, then there is `x ∈ KK`, small and positive at `j0`,
and positive rationals `s_k` such that every `r_i - x` is a POSITIVE rational combination of the `s_k w / (w² + s_k²)`, `w = 2 (x + root)`.
-/

namespace Erdos634.Draft.Wk104

open Polynomial Filter Topology

variable (n : ℕ)

/-- `cos (2π/n)` -/
noncomputable def gam : ℝ := Real.cos (2 * Real.pi / n)

/-- its minimal polynomial over `ℚ` -/
noncomputable def mp : ℚ[X] := minpoly ℚ (gam n)

theorem cheb_aeval (hn : 0 < n) : aeval (gam n) (Chebyshev.T ℚ n - 1) = 0 := by
  have h1 : aeval (gam n) (Chebyshev.T ℚ n) = 1 := by
    rw [aeval_def, eval₂_eq_eval_map, Chebyshev.map_T, gam, Chebyshev.T_real_cos]
    have : ((n : ℤ) : ℝ) * (2 * Real.pi / n) = 2 * Real.pi := by
      have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      push_cast; field_simp
    rw [this, Real.cos_two_pi]
  rw [map_sub, map_one, h1, sub_self]

theorem cheb_ne (hn : 0 < n) : (Chebyshev.T ℚ n - 1 : ℚ[X]) ≠ 0 := by
  intro h
  have h1 : (Chebyshev.T ℚ n : ℚ[X]) = 1 := sub_eq_zero.mp h
  have h2 := congrArg natDegree h1
  rw [Chebyshev.natDegree_T, natDegree_one] at h2
  omega

theorem gam_int (hn : 0 < n) : IsIntegral ℚ (gam n) :=
  (show IsAlgebraic ℚ (gam n) from ⟨_, cheb_ne n hn, cheb_aeval n hn⟩).isIntegral

theorem mp_irred (hn : 0 < n) : Irreducible (mp n) := minpoly.irreducible (gam_int n hn)

theorem mp_ne (hn : 0 < n) : mp n ≠ 0 := minpoly.ne_zero (gam_int n hn)

/-- every complex root of the minimal polynomial is a real cosine -/
theorem root_real (hn : 0 < n) {z : ℂ} (hz : aeval z (mp n) = 0) : ∃ t : ℝ, z = (t : ℂ) ∧ |t| ≤ 1 := by
  have hdvd : mp n ∣ (Chebyshev.T ℚ n - 1) := minpoly.dvd ℚ (gam n) (cheb_aeval n hn)
  have h1 : aeval z (Chebyshev.T ℚ n - 1) = 0 := by
    obtain ⟨g, hg⟩ := hdvd
    rw [hg, map_mul, hz, zero_mul]
  have h2 : (Chebyshev.T ℂ n).eval z = 1 := by
    rw [map_sub, map_one, sub_eq_zero, aeval_def, eval₂_eq_eval_map, Chebyshev.map_T] at h1
    exact h1
  obtain ⟨θ, hθ⟩ : ∃ θ : ℂ, Complex.cos θ = z := Complex.cos_surjective z
  rw [← hθ, Chebyshev.T_complex_cos] at h2
  obtain ⟨k, hk⟩ := Complex.cos_eq_one_iff.mp h2
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have e : θ = (((k : ℝ) * (2 * Real.pi) / n : ℝ) : ℂ) := by
    push_cast
    rw [eq_div_iff hnC]
    push_cast at hk
    rw [hk]; ring
  refine ⟨Real.cos ((k : ℝ) * (2 * Real.pi) / n), ?_, Real.abs_cos_le_one _⟩
  rw [← hθ, e, Complex.ofReal_cos]

/-- the degree -/
noncomputable def dg : ℕ := (mp n).natDegree

/-- there are `dg n` distinct real roots, all in `[-1, 1]` -/
theorem exists_roots (hn : 0 < n) : ∃ rt : Fin (dg n) → ℝ, Function.Injective rt ∧ (∀ j, aeval (rt j) (mp n) = 0) ∧
    (∀ j, |rt j| ≤ 1) := by
  classical
  have hsep : (mp n).Separable := (mp_irred n hn).separable
  have hcard : Fintype.card ((mp n).rootSet ℂ) = dg n :=
    card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _)
  let e := Fintype.equivFinOfCardEq hcard
  have hz : ∀ j, aeval ((e.symm j : (mp n).rootSet ℂ) : ℂ) (mp n) = 0 := fun j => aeval_eq_zero_of_mem_rootSet (e.symm j).2
  have hr := fun j => root_real n hn (hz j)
  choose rt h1 h2 using hr
  refine ⟨rt, ?_, ?_, h2⟩
  · intro i j hij
    apply e.symm.injective
    apply Subtype.ext
    rw [h1 i, h1 j, hij]
  · intro j
    have := hz j
    rw [h1 j] at this
    have h3 : aeval ((algebraMap ℝ ℂ) (rt j)) (mp n) = (algebraMap ℝ ℂ) (aeval (rt j) (mp n)) :=
      aeval_algebraMap_apply ℂ (rt j) (mp n)
    rw [show ((rt j : ℝ) : ℂ) = (algebraMap ℝ ℂ) (rt j) from rfl, h3] at this
    exact (algebraMap ℝ ℂ).injective (by rw [this, map_zero])

/-- `γ` is among them -/
theorem gam_mem (hn : 0 < n) (rt : Fin (dg n) → ℝ) (hinj : Function.Injective rt) (hrt : ∀ j, aeval (rt j) (mp n) = 0) :
    ∃ j0, rt j0 = gam n := by
  classical
  by_contra h
  push_neg at h
  have hg : aeval (gam n) (mp n) = 0 := minpoly.aeval ℚ (gam n)
  set P : ℝ[X] := (mp n).map (algebraMap ℚ ℝ) with hP
  have hP0 : P ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ ℝ).injective).mpr (mp_ne n hn)
  have hmem : ∀ t : ℝ, aeval t (mp n) = 0 → t ∈ P.roots.toFinset := by
    intro t ht
    rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot.def, hP, ← eval₂_eq_eval_map, ← aeval_def]
    exact ht
  have hsub : insert (gam n) (Finset.univ.image rt) ⊆ P.roots.toFinset := by
    intro t ht
    rcases Finset.mem_insert.mp ht with h' | h'
    · rw [h']; exact hmem _ hg
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h'
      exact hmem _ (hrt j)
  have hnot : gam n ∉ Finset.univ.image rt := by
    intro h'
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp h'
    exact h j hj
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at h1
  have h2 : P.roots.toFinset.card ≤ P.natDegree := le_trans (Multiset.toFinset_card_le _) (card_roots' P)
  have h3 : P.natDegree = dg n := by rw [hP, natDegree_map]; rfl
  omega

/-- strictness: no root is `±1` -/
theorem root_lt_one (hn : 0 < n) (hg : |gam n| < 1) {t : ℝ} (ht : aeval t (mp n) = 0) (hle : |t| ≤ 1) : |t| < 1 := by
  refine lt_of_le_of_ne hle (fun h => ?_)
  have key : ∀ q : ℚ, (q : ℝ) = t → gam n = t := by
    intro q hq
    have h0 : aeval q (mp n) = 0 := by
      have h3 : aeval ((algebraMap ℚ ℝ) q) (mp n) = (algebraMap ℚ ℝ) (aeval q (mp n)) := aeval_algebraMap_apply ℝ q (mp n)
      rw [show (algebraMap ℚ ℝ) q = t by simpa using hq, ht] at h3
      exact (algebraMap ℚ ℝ).injective (by rw [← h3, map_zero])
    have hd : (X - C q) ∣ mp n := by
      rw [dvd_iff_isRoot]
      simpa [coe_aeval_eq_eval] using h0
    have hass : Associated (X - C q) (mp n) :=
      (irreducible_X_sub_C q).associated_of_dvd (mp_irred n hn) hd
    have heq : X - C q = mp n :=
      eq_of_monic_of_associated (monic_X_sub_C q) (minpoly.monic (gam_int n hn)) hass
    have := minpoly.aeval ℚ (gam n)
    change aeval (gam n) (mp n) = 0 at this
    rw [← heq, map_sub, aeval_X, aeval_C, sub_eq_zero] at this
    rw [this, ← hq]; simp
  rcases (abs_eq (zero_le_one)).mp h with h' | h'
  · rw [key 1 (by rw [h']; norm_num), h'] at hg
    simp at hg
  · rw [key (-1) (by rw [h']; norm_num), h'] at hg
    simp at hg

/-- the field `Q(γ)` -/
abbrev KK := AdjoinRoot (mp n)

section places
variable [Fact (Irreducible (mp n))]
variable (rt : Fin (dg n) → ℝ) (hrt : ∀ j, aeval (rt j) (mp n) = 0)

/-- the place `j` -/
noncomputable def phi (j : Fin (dg n)) : KK n →+* ℝ :=
  AdjoinRoot.lift (algebraMap ℚ ℝ) (rt j) (by rw [← aeval_def]; exact hrt j)

theorem phi_root (j : Fin (dg n)) : phi n rt hrt j (AdjoinRoot.root (mp n)) = rt j := AdjoinRoot.lift_root _

theorem phi_rat (j : Fin (dg n)) (q : ℚ) : phi n rt hrt j (q : KK n) = (q : ℝ) := map_ratCast _ q

/-- weak approximation at the real places -/
theorem weak_approx (hinj : Function.Injective rt) (t : Fin (dg n) → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : KK n, ∀ j, |phi n rt hrt j z - t j| < ε := by
  classical
  set V : Matrix (Fin (dg n)) (Fin (dg n)) ℝ := Matrix.vandermonde rt with hV
  have hdet : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hinj
  set x : Fin (dg n) → ℝ := V⁻¹.mulVec t with hx
  have hVx : V.mulVec x = t := by
    rw [hx, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  have hcont : Continuous (fun y : Fin (dg n) → ℝ => V.mulVec y) := Continuous.matrix_mulVec continuous_const continuous_id
  have hopen : IsOpen ((fun y : Fin (dg n) → ℝ => V.mulVec y) ⁻¹' Metric.ball t ε) := Metric.isOpen_ball.preimage hcont
  have hne : ((fun y : Fin (dg n) → ℝ => V.mulVec y) ⁻¹' Metric.ball t ε).Nonempty :=
    ⟨x, by simp [hVx, hε]⟩
  have hdense : DenseRange (Pi.map (fun _ : Fin (dg n) => ((↑) : ℚ → ℝ))) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  obtain ⟨q, hq⟩ := hdense.exists_mem_open hopen hne
  refine ⟨∑ k : Fin (dg n), (q k : KK n) * (AdjoinRoot.root (mp n)) ^ (k : ℕ), fun j => ?_⟩
  have e : phi n rt hrt j (∑ k : Fin (dg n), (q k : KK n) * (AdjoinRoot.root (mp n)) ^ (k : ℕ))
      = V.mulVec (Pi.map (fun _ : Fin (dg n) => ((↑) : ℚ → ℝ)) q) j := by
    rw [map_sum]
    simp only [Matrix.mulVec, dotProduct, hV, Matrix.vandermonde_apply, Pi.map_apply]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [map_mul, map_pow, phi_rat, phi_root]; ring
  rw [e]
  have h1 : dist (V.mulVec (Pi.map (fun _ : Fin (dg n) => ((↑) : ℚ → ℝ)) q)) t < ε := hq
  have h2 := dist_le_pi_dist (V.mulVec (Pi.map (fun _ : Fin (dg n) => ((↑) : ℚ → ℝ)) q)) t j
  rw [← Real.dist_eq]
  exact lt_of_le_of_lt h2 h1

/-- `d` elements with nonsingular place matrix span `Q(γ)` over `ℚ` -/
theorem span_of_det (hn : 0 < n) (g : Fin (dg n) → KK n)
    (hdet : (Matrix.of fun j k => phi n rt hrt j (g k)).det ≠ 0) (z : KK n) :
    ∃ q : Fin (dg n) → ℚ, z = ∑ k, (q k : KK n) * g k := by
  classical
  have smul_eq : ∀ (a : ℚ) (y : KK n), a • y = (a : KK n) * y := fun a y => Rat.smul_def a y
  have li : LinearIndependent ℚ g := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have h0 : (Matrix.of fun j k => phi n rt hrt j (g k)).mulVec (fun k => (a k : ℝ)) = 0 := by
      funext j
      have := congrArg (phi n rt hrt j) ha
      rw [map_sum, map_zero] at this
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← this]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [smul_eq, map_mul, phi_rat]; ring
    have h1 := Matrix.eq_zero_of_mulVec_eq_zero hdet h0
    intro i
    have := congrFun h1 i
    simpa using this
  have pb := AdjoinRoot.powerBasis (mp_ne n hn)
  have hfr : Module.finrank ℚ (KK n) = dg n := by
    rw [(AdjoinRoot.powerBasis (mp_ne n hn)).finrank, AdjoinRoot.powerBasis_dim]; rfl
  have hspan : Submodule.span ℚ (Set.range g) = ⊤ := by
    have : FiniteDimensional ℚ (KK n) := (AdjoinRoot.powerBasis (mp_ne n hn)).finite
    refine li.span_eq_top_of_card_eq_finrank' ?_
    rw [Fintype.card_fin, hfr]
  have hz : z ∈ Submodule.span ℚ (Set.range g) := by rw [hspan]; trivial
  obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hz
  refine ⟨q, ?_⟩
  rw [← hq]
  exact Finset.sum_congr rfl (fun k _ => smul_eq _ _)

end places

/-- `u / (u² + 1)` -/
noncomputable def fk (u : ℝ) : ℝ := u / (u ^ 2 + 1)

theorem fk_cont : Continuous fk := by
  unfold fk
  exact continuous_id.div (by fun_prop) (fun u => by positivity)

theorem fk_inv {u : ℝ} (hu : u ≠ 0) : fk u⁻¹ = fk u := by
  unfold fk
  have h1 : u ^ 2 + 1 ≠ 0 := by positivity
  have h2 : (u⁻¹) ^ 2 + 1 ≠ 0 := by positivity
  rw [div_eq_div_iff h2 h1]
  field_simp
  ring

theorem kern_eq {S W : ℝ} (hS : S ≠ 0) : S * W / (W ^ 2 + S ^ 2) = fk (W / S) := by
  unfold fk
  have h1 : W ^ 2 + S ^ 2 ≠ 0 := by
    have : 0 < S ^ 2 := by positivity
    positivity
  have h2 : (W / S) ^ 2 + 1 ≠ 0 := by positivity
  rw [div_eq_div_iff h1 h2]
  field_simp

section foster
variable [Fact (Irreducible (mp n))]
variable (rt : Fin (dg n) → ℝ) (hrt : ∀ j, aeval (rt j) (mp n) = 0)

theorem foster (hn : 0 < n) (hinj : Function.Injective rt) (j0 : Fin (dg n)) (h0 : 0 < rt j0) {I : ℕ} (r : Fin I → KK n)
    (hpos : ∀ i j, j ≠ j0 → 0 < phi n rt hrt j (r i + AdjoinRoot.root (mp n)))
    (hpos0 : ∀ i, 0 < phi n rt hrt j0 (r i)) :
    ∃ (x : KK n) (s : Fin (dg n) → ℚ), 0 < phi n rt hrt j0 x ∧ (∀ k, 0 < s k) ∧
      ∀ i, ∃ q : Fin (dg n) → ℚ, (∀ k, 0 < q k) ∧
        phi n rt hrt j0 (r i - x) = ∑ k, (q k : ℝ) * ((s k : ℝ) * (2 * (phi n rt hrt j0 x + rt j0))
          / ((2 * (phi n rt hrt j0 x + rt j0)) ^ 2 + (s k : ℝ) ^ 2)) := by
  classical
  set γ : KK n := AdjoinRoot.root (mp n) with hγ
  -- the small parameter and the scales
  set u : ℕ → ℝ := fun m => ((m : ℝ) + 2)⁻¹ with hu
  have upos : ∀ m, 0 < u m := fun m => by simp only [hu]; positivity
  have ule : ∀ m, u m ≤ 1 / 2 := by
    intro m
    simp only [hu]
    rw [one_div]
    exact inv_anti₀ two_pos (by have : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith)
  have ult : ∀ m, u m < 1 := fun m => lt_of_le_of_lt (ule m) (by norm_num)
  have utend : Tendsto u atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => (m : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact tendsto_inv_atTop_zero.comp h1
  set ex : Fin (dg n) → ℕ := fun j => if j = j0 then 0 else j.val + 2 with hex
  have exinj : Function.Injective ex := by
    intro i j h
    simp only [hex] at h
    split_ifs at h with h1 h2 h2
    · rw [h1, h2]
    · exact Fin.ext (by omega)
  have exle : ∀ j, ex j ≤ dg n + 2 := by
    intro j
    simp only [hex]
    split_ifs <;> omega
  set eps : ℕ → ℝ := fun m => u m ^ (dg n + 3) with heps
  have epspos : ∀ m, 0 < eps m := fun m => pow_pos (upos m) _
  have eps_le : ∀ m j, eps m ≤ u m ^ ex j * u m := by
    intro m j
    simp only [heps]
    rw [← pow_succ]
    exact pow_le_pow_of_le_one (upos m).le (ult m).le (by have := exle j; omega)
  set tg : ℕ → Fin (dg n) → ℝ := fun m j => if j = j0 then u m else u m ^ ex j / 2 - rt j with htg
  have hX := fun m => weak_approx n rt hrt hinj (tg m) (epspos m)
  choose X hXb using hX
  -- the values of x at the places
  have xlim : ∀ j, Tendsto (fun m => phi n rt hrt j (X m)) atTop (𝓝 (if j = j0 then 0 else - rt j)) := by
    intro j
    have e0 : Tendsto eps atTop (𝓝 0) := by
      have := utend.pow (dg n + 3)
      simpa [heps, zero_pow] using this
    have h1 : Tendsto (fun m => phi n rt hrt j (X m) - tg m j) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun m => ?_) e0
      rw [Real.norm_eq_abs]; exact (hXb m j).le
    have h2 : Tendsto (fun m => tg m j) atTop (𝓝 (if j = j0 then 0 else - rt j)) := by
      by_cases hj : j = j0
      · simp only [htg, hj, if_true]; exact utend
      · simp only [htg, if_neg hj]
        have hexj : ex j ≠ 0 := by simp only [hex, if_neg hj]; omega
        have := ((utend.pow (ex j)).div_const 2).sub_const (rt j)
        rw [zero_pow hexj] at this
        simpa using this
    have := h1.add h2
    simpa using this
  have x0pos : ∀ m, 0 < phi n rt hrt j0 (X m) := by
    intro m
    have h1 := hXb m j0
    have h2 : tg m j0 = u m := by simp [htg]
    rw [h2, abs_lt] at h1
    have h3 : eps m < u m := by
      have h4 := eps_le m j0
      have h5 : ex j0 = 0 := by simp [hex]
      rw [h5, pow_zero, one_mul] at h4
      refine lt_of_le_of_ne h4 (fun h => ?_)
      have : u m ^ (dg n + 3) < u m ^ 1 := pow_lt_pow_right_of_lt_one₀ (upos m) (ult m) (by omega)
      rw [pow_one] at this
      exact (ne_of_lt this) h
    linarith [h1.1]
  set W : ℕ → Fin (dg n) → ℝ := fun m j => 2 * (phi n rt hrt j (X m) + rt j) with hW
  -- `W m j / u m ^ ex j` converges to a positive number
  set L : Fin (dg n) → ℝ := fun j => if j = j0 then 2 * rt j0 else 1 with hL
  have Lpos : ∀ j, 0 < L j := by
    intro j; simp only [hL]; split_ifs <;> linarith
  have Wlim : ∀ j, Tendsto (fun m => W m j / u m ^ ex j) atTop (𝓝 (L j)) := by
    intro j
    by_cases hj : j = j0
    · have e1 : ex j = 0 := by simp [hex, hj]
      have h1 := ((xlim j).add_const (rt j)).const_mul 2
      rw [if_pos hj] at h1
      simp only [e1, pow_zero, div_one, hL, if_pos hj]
      rw [hj] at h1 ⊢
      simpa [hW] using h1
    · have h1 : Tendsto (fun m => W m j / u m ^ ex j - 1) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun m => ?_) (by simpa using utend.const_mul 2)
        rw [Real.norm_eq_abs]
        have hp : 0 < u m ^ ex j := pow_pos (upos m) _
        have h2 := hXb m j
        have h3 : tg m j = u m ^ ex j / 2 - rt j := by simp [htg, hj]
        rw [h3] at h2
        have e : W m j / u m ^ ex j - 1 = 2 * (phi n rt hrt j (X m) - (u m ^ ex j / 2 - rt j)) / u m ^ ex j := by
          simp only [hW]; field_simp; ring
        rw [e, abs_div, abs_of_pos hp, abs_mul, abs_two, div_le_iff₀ hp]
        have := eps_le m j
        nlinarith
      have := h1.add_const 1
      simpa [hL, hj] using this
  have Wpos_ev : ∀ᶠ m in atTop, ∀ j, 0 < W m j := by
    rw [eventually_all]
    intro j
    filter_upwards [(Wlim j).eventually (lt_mem_nhds (Lpos j))] with m hm
    have hp : 0 < u m ^ ex j := pow_pos (upos m) _
    have := mul_pos hm hp
    rwa [div_mul_cancel₀ _ hp.ne'] at this
  -- the rationals `s`
  have hs : ∀ m k, ∃ s : ℚ, (0 < W m k → W m k < (s : ℝ) ∧ (s : ℝ) < W m k * (1 + u m)) := by
    intro m k
    by_cases h : 0 < W m k
    · have : W m k < W m k * (1 + u m) := by
        have := mul_pos h (upos m); nlinarith
      obtain ⟨s, h1, h2⟩ := exists_rat_btwn this
      exact ⟨s, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose sq hsq using hs
  set Sx : ℕ → Fin (dg n) → ℝ := fun m k => (sq m k : ℝ) with hSx
  have Slim : ∀ k, Tendsto (fun m => Sx m k / u m ^ ex k) atTop (𝓝 (L k)) := by
    intro k
    have hup : Tendsto (fun m => W m k / u m ^ ex k * (1 + u m)) atTop (𝓝 (L k)) := by
      have := (Wlim k).mul (utend.const_add 1)
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (Wlim k) hup ?_ ?_
    · filter_upwards [Wpos_ev] with m hm
      exact div_le_div_of_nonneg_right (hsq m k (hm k)).1.le (pow_pos (upos m) _).le
    · filter_upwards [Wpos_ev] with m hm
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (hsq m k (hm k)).2.le (pow_pos (upos m) _).le
  set F : ℕ → Matrix (Fin (dg n)) (Fin (dg n)) ℝ := fun m => Matrix.of fun j k => fk (W m j / Sx m k) with hF
  set Finf : Matrix (Fin (dg n)) (Fin (dg n)) ℝ := (1/2 : ℝ) • 1 with hFinf
  have Flim : Tendsto F atTop (𝓝 Finf) := by
    refine tendsto_pi_nhds.mpr (fun j => tendsto_pi_nhds.mpr (fun k => ?_))
    have ratio : ∀ a b : Fin (dg n), ex b < ex a → Tendsto (fun m => (W m a / u m ^ ex a) / (Sx m b / u m ^ ex b) * u m ^ (ex a - ex b)) atTop (𝓝 0) := by
      intro a b hab
      have h1 := (Wlim a).div (Slim b) (Lpos b).ne'
      have h2 := utend.pow (ex a - ex b)
      rw [zero_pow (by omega)] at h2
      have := h1.mul h2
      simpa using this
    have ratio' : ∀ a b : Fin (dg n), ex b < ex a → Tendsto (fun m => (Sx m a / u m ^ ex a) / (W m b / u m ^ ex b) * u m ^ (ex a - ex b)) atTop (𝓝 0) := by
      intro a b hab
      have h1 := (Slim a).div (Wlim b) (Lpos b).ne'
      have h2 := utend.pow (ex a - ex b)
      rw [zero_pow (by omega)] at h2
      have := h1.mul h2
      simpa using this
    have alg : ∀ (m : ℕ) (P Q : ℝ) (a b : ℕ), b < a → (P / u m ^ a) / (Q / u m ^ b) * u m ^ (a - b) = P / Q := by
      intro m P Q a b hab
      have h1 : u m ^ a = u m ^ b * u m ^ (a - b) := by rw [← pow_add]; congr 1; omega
      have h2 : u m ^ b ≠ 0 := (pow_pos (upos m) _).ne'
      have h3 : u m ^ (a - b) ≠ 0 := (pow_pos (upos m) _).ne'
      rw [h1]
      by_cases hQ : Q = 0
      · simp [hQ]
      · field_simp
    by_cases hjk : j = k
    · subst hjk
      have e : Finf j j = fk 1 := by
        simp [hFinf, fk]; norm_num
      rw [e]
      have h1 : Tendsto (fun m => W m j / Sx m j) atTop (𝓝 1) := by
        have := (Wlim j).div (Slim j) (Lpos j).ne'
        rw [div_self (Lpos j).ne'] at this
        refine this.congr (fun m => ?_)
        have : u m ^ ex j ≠ 0 := (pow_pos (upos m) _).ne'
        simp only [Pi.div_apply]
        by_cases hQ : Sx m j = 0
        · simp [hQ]
        · field_simp
      exact (fk_cont.tendsto 1).comp h1
    · have e : Finf j k = fk 0 := by
        simp [hFinf, fk, Matrix.one_apply_ne hjk]
      rw [e]
      have hne : ex j ≠ ex k := fun h => hjk (exinj h)
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have h1 : Tendsto (fun m => Sx m k / W m j) atTop (𝓝 0) :=
          (ratio' k j hlt).congr (fun m => alg m _ _ _ _ hlt)
        have h2 := (fk_cont.tendsto 0).comp h1
        refine h2.congr' ?_
        filter_upwards [Wpos_ev] with m hm
        have hS : 0 < Sx m k := lt_trans (hm k) (hsq m k (hm k)).1
        have e1 : Sx m k / W m j = (W m j / Sx m k)⁻¹ := by rw [inv_div]
        show fk (Sx m k / W m j) = fk (W m j / Sx m k)
        rw [e1, fk_inv (div_ne_zero (hm j).ne' hS.ne')]
      · have h1 : Tendsto (fun m => W m j / Sx m k) atTop (𝓝 0) :=
          (ratio j k hlt).congr (fun m => alg m _ _ _ _ hlt)
        exact (fk_cont.tendsto 0).comp h1
  have detinf : Finf.det ≠ 0 := by
    rw [hFinf, Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ (by norm_num)
  have det_ev : ∀ᶠ m in atTop, (F m).det ≠ 0 := by
    have : Tendsto (fun m => (F m).det) atTop (𝓝 Finf.det) :=
      ((Continuous.matrix_det continuous_id).tendsto Finf).comp Flim
    exact this.eventually_ne detinf
  have invlim : Tendsto (fun m => (F m)⁻¹) atTop (𝓝 Finf⁻¹) := by
    have hc : ContinuousAt Inv.inv Finf := by
      refine continuousAt_matrix_inv Finf ?_
      have : (Ring.inverse : ℝ → ℝ) = Inv.inv := by
        funext y; exact Ring.inverse_eq_inv y
      rw [this]
      exact continuousAt_inv₀ detinf
    exact hc.tendsto.comp Flim
  have infinv : Finf⁻¹ = (2 : ℝ) • (1 : Matrix (Fin (dg n)) (Fin (dg n)) ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [hFinf, Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul]
    norm_num
  -- the right-hand sides
  set v : Fin I → ℕ → Fin (dg n) → ℝ := fun i m j => phi n rt hrt j (r i - X m) with hv
  set vinf : Fin I → Fin (dg n) → ℝ := fun i j => if j = j0 then phi n rt hrt j0 (r i) else phi n rt hrt j (r i + γ) with hvinf
  have vpos : ∀ i j, 0 < vinf i j := by
    intro i j
    simp only [hvinf]
    split_ifs with h
    · exact hpos0 i
    · exact hpos i j h
  have vlim : ∀ i, Tendsto (v i) atTop (𝓝 (vinf i)) := by
    intro i
    refine tendsto_pi_nhds.mpr (fun j => ?_)
    have h1 := (xlim j).const_sub (phi n rt hrt j (r i))
    have e : vinf i j = phi n rt hrt j (r i) - (if j = j0 then 0 else - rt j) := by
      simp only [hvinf]
      split_ifs with h
      · rw [h, sub_zero]
      · rw [map_add, hγ, phi_root, sub_neg_eq_add]
    rw [e]
    refine h1.congr (fun m => ?_)
    simp only [hv, map_sub]
  have Qlim : ∀ i, Tendsto (fun m => (F m)⁻¹.mulVec (v i m)) atTop (𝓝 ((2 : ℝ) • vinf i)) := by
    intro i
    have h1 : Continuous (fun p : Matrix (Fin (dg n)) (Fin (dg n)) ℝ × (Fin (dg n) → ℝ) => p.1.mulVec p.2) :=
      Continuous.matrix_mulVec continuous_fst continuous_snd
    have h2 := (h1.tendsto (Finf⁻¹, vinf i)).comp (invlim.prodMk_nhds (vlim i))
    have e : Finf⁻¹.mulVec (vinf i) = (2 : ℝ) • vinf i := by
      rw [infinv, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [← e]
    exact h2
  have Qpos_ev : ∀ᶠ m in atTop, ∀ i k, 0 < (F m)⁻¹.mulVec (v i m) k := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro k
    have h1 := (tendsto_pi_nhds.mp (Qlim i)) k
    have : 0 < ((2 : ℝ) • vinf i) k := by
      simp only [Pi.smul_apply, smul_eq_mul]
      have := vpos i k; positivity
    exact h1.eventually (lt_mem_nhds this)
  have vpos_ev : ∀ᶠ m in atTop, ∀ i, 0 < v i m j0 := by
    rw [eventually_all]
    intro i
    have h1 := (tendsto_pi_nhds.mp (vlim i)) j0
    exact h1.eventually (lt_mem_nhds (vpos i j0))
  -- choose one good index
  obtain ⟨m, hm1, hm2, hm3, -⟩ := (Wpos_ev.and (det_ev.and (Qpos_ev.and vpos_ev))).exists
  have Spos : ∀ k, 0 < Sx m k := fun k => lt_trans (hm1 k) (hsq m k (hm1 k)).1
  have sqpos : ∀ k, 0 < sq m k := fun k => by
    have := Spos k
    simp only [hSx] at this
    exact_mod_cast this
  refine ⟨X m, sq m, x0pos m, sqpos, fun i => ?_⟩
  set w : KK n := 2 * (X m + γ) with hw
  have phiw : ∀ j, phi n rt hrt j w = W m j := by
    intro j
    rw [hw, map_mul, map_add, hγ, phi_root, map_ofNat]
  have den_ne : ∀ k, w ^ 2 + (sq m k : KK n) ^ 2 ≠ 0 := by
    intro k h
    have := congrArg (phi n rt hrt j0) h
    rw [map_add, map_pow, map_pow, map_zero, phiw, phi_rat] at this
    have h1 : 0 < W m j0 ^ 2 := pow_pos (hm1 j0) 2
    have h2 : 0 ≤ (sq m k : ℝ) ^ 2 := sq_nonneg _
    linarith
  set g : Fin (dg n) → KK n := fun k => (sq m k : KK n) * w / (w ^ 2 + (sq m k : KK n) ^ 2) with hg
  have phig : ∀ j k, phi n rt hrt j (g k) = F m j k := by
    intro j k
    simp only [hg, hF, Matrix.of_apply]
    rw [map_div₀, map_mul, map_add, map_pow, map_pow, phiw, phi_rat]
    exact kern_eq (Spos k).ne'
  have gmat : (Matrix.of fun j k => phi n rt hrt j (g k)) = F m := by
    ext j k; rw [Matrix.of_apply, phig]
  obtain ⟨q, hq⟩ := span_of_det n rt hrt hn g (by rw [gmat]; exact hm2) (r i - X m)
  have hsys : (F m).mulVec (fun k => (q k : ℝ)) = v i m := by
    funext j
    have := congrArg (phi n rt hrt j) hq
    rw [map_sum] at this
    simp only [hv]
    rw [this]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [map_mul, phi_rat, phig]; ring
  have hqr : (fun k => (q k : ℝ)) = (F m)⁻¹.mulVec (v i m) := by
    rw [← hsys, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hm2), Matrix.one_mulVec]
  refine ⟨q, fun k => ?_, ?_⟩
  · have h1 := hm3 i k
    rw [← hqr] at h1
    have h2 : (0 : ℝ) < (q k : ℝ) := h1
    exact_mod_cast h2
  · have := congrFun hsys j0
    simp only [hv] at this
    rw [← this]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have e1 : 2 * (phi n rt hrt j0 (X m) + rt j0) = W m j0 := rfl
    rw [e1, show ((sq m k : ℚ) : ℝ) = Sx m k from rfl, kern_eq (Spos k).ne']
    simp only [hF, Matrix.of_apply]
    ring

end foster

end Erdos634.Draft.Wk104
