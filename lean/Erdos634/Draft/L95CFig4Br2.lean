import Erdos634.Draft.L95CFig4Br1

/-!
# L95C Fig4Br2: context, scaled distances, the four tiles of Fig. 4 as `RatSimTile` (Stage C2 bridge, 2026-10-26)

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) 79-94, Thm 2.4, Fig. 4), Beeson, Beeson-Zhang, Zhang, Roșu, Paliy, Herdt, Mihaletzky.
`Ctx`: a rational tile `R` with `R.a = a0 R.c`, `R.b = (1 - a0^2) R.c`, `0 < a0 < 1` (the hypotheses of `LaczL24.thm24_first`).  `s = a0/2`, `c = cos(alpha/2) = sqrt(1 - s^2)`,
`rho = R.c / (4 s^2 c)`; the scaled picture has every side equal to `R.c` times a rational number (`dist_Q`).
-/

namespace Erdos634.L95C.F4

open Erdos634.Geometry Erdos634.CertCoord Erdos634.L95C.Gen Erdos634.LaczL22 Erdos634.LaczL21

structure Ctx where
  R : RTri
  a0 : ℚ
  ha0q : 0 < a0
  ha1q : a0 < 1
  hA : R.a = a0 * R.c
  hB : R.b = (1 - a0 ^ 2) * R.c

def lAB (a0 : ℚ) : ℚ := 1
def lBC (a0 : ℚ) : ℚ := a0
def lCA (a0 : ℚ) : ℚ := 1 - a0^2
def lCD (a0 : ℚ) : ℚ := (a0^4 - 2*a0^2 + 1)/a0
def lDA (a0 : ℚ) : ℚ := (1 - a0^2)/a0
def lDE (a0 : ℚ) : ℚ := (1 - a0^2)/a0^2
def lEA (a0 : ℚ) : ℚ := (a0^4 - 2*a0^2 + 1)/a0^2
def lCF (a0 : ℚ) : ℚ := (a0^4 - 2*a0^2 + 1)/a0^2
def lFD (a0 : ℚ) : ℚ := (-a0^6 + 3*a0^4 - 3*a0^2 + 1)/a0^2
def lGB (a0 : ℚ) : ℚ := (a0^4 - a0^2 + 1)/a0^2
def lGF (a0 : ℚ) : ℚ := 1
def lBF (a0 : ℚ) : ℚ := (2*a0^8 - 5*a0^6 + 7*a0^4 - 4*a0^2 + 1)/a0^4
def lFC (a0 : ℚ) : ℚ := (a0^4 - 2*a0^2 + 1)/a0^2
def lBE (a0 : ℚ) : ℚ := (a0^4 - a0^2 + 1)/a0^2
def lGE (a0 : ℚ) : ℚ := (-a0^6 + 3*a0^4 - 3*a0^2 + 2)/a0^2

namespace Ctx

variable (X : Ctx)

noncomputable def s : ℝ := (X.a0 : ℝ) / 2
noncomputable def c : ℝ := Real.sqrt (1 - X.s ^ 2)

theorem s_pos : 0 < X.s := by
  have : (0 : ℝ) < X.a0 := by exact_mod_cast X.ha0q
  unfold s; positivity

theorem s_lt : X.s < 1 / 2 := by
  have : (X.a0 : ℝ) < 1 := by exact_mod_cast X.ha1q
  unfold s; linarith

theorem c_pos : 0 < X.c := by
  have := X.s_lt; have := X.s_pos
  unfold c; apply Real.sqrt_pos.mpr; nlinarith

theorem hcs : X.c ^ 2 + X.s ^ 2 = 1 := by
  have := X.s_lt; have := X.s_pos
  unfold c; rw [Real.sq_sqrt (by nlinarith)]; ring

noncomputable def ρ : ℝ := (X.R.c : ℝ) / (4 * X.s ^ 2 * X.c)

theorem ρ_pos : 0 < X.ρ := by
  have := X.R.pc; have := X.s_pos; have := X.c_pos
  unfold ρ; positivity

theorem dist_Q (p q : P2) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (h : dsq p q = 16 * X.s ^ 4 * X.c ^ 2 * ℓ ^ 2) :
    dist (pt (sm X.ρ p)) (pt (sm X.ρ q)) = X.R.c * ℓ := by
  have h1 : dist (pt (sm X.ρ p)) (pt (sm X.ρ q)) ^ 2 = (X.R.c * ℓ) ^ 2 := by
    rw [dist_pt_sq, dsq_sm, h]
    have hs := X.s_pos; have hc := X.c_pos
    unfold ρ
    field_simp
    ring
  have hRc : (0 : ℝ) < X.R.c := by exact_mod_cast X.R.pc
  exact (sq_eq_sq₀ dist_nonneg (mul_nonneg hRc.le hℓ)).mp h1

/-- Rational tile: the three sides. -/
theorem Rd01 : dist (X.R.Δ.pts 0) (X.R.Δ.pts 1) = (1 : ℚ) * X.R.c := by push_cast; rw [X.R.hc]; ring
theorem Rd12 : dist (X.R.Δ.pts 1) (X.R.Δ.pts 2) = X.a0 * X.R.c := by rw [X.R.ha, X.hA]; push_cast; ring
theorem Rd20 : dist (X.R.Δ.pts 2) (X.R.Δ.pts 0) = (1 - X.a0 ^ 2 : ℚ) * X.R.c := by rw [X.R.hb, X.hB]; push_cast; ring

/-- The generic tile lemma. -/
theorem tile_of {p q r : P2} (h : 0 < D3 p q r) (σ : Equiv.Perm (Fin 3)) (k : ℚ) (hk : 0 < k)
    (l01 l12 l20 m01 m12 m20 : ℚ) (hl01 : 0 ≤ (l01 : ℝ)) (hl12 : 0 ≤ (l12 : ℝ)) (hl20 : 0 ≤ (l20 : ℝ))
    (d01 : dsq p q = 16 * X.s ^ 4 * X.c ^ 2 * (l01 : ℝ) ^ 2) (d12 : dsq q r = 16 * X.s ^ 4 * X.c ^ 2 * (l12 : ℝ) ^ 2)
    (d20 : dsq r p = 16 * X.s ^ 4 * X.c ^ 2 * (l20 : ℝ) ^ 2)
    (m01e : dist (X.R.Δ.pts (σ 0)) (X.R.Δ.pts (σ 1)) = m01 * X.R.c)
    (m12e : dist (X.R.Δ.pts (σ 1)) (X.R.Δ.pts (σ 2)) = m12 * X.R.c)
    (m20e : dist (X.R.Δ.pts (σ 2)) (X.R.Δ.pts (σ 0)) = m20 * X.R.c)
    (e01 : l01 = k * m01) (e12 : l12 = k * m12) (e20 : l20 = k * m20) :
    RatSimTile X.R.Δ (tri (sm X.ρ p) (sm X.ρ q) (sm X.ρ r) (tri_sm_pos X.ρ_pos.ne' h)) := by
  have y01 := X.dist_Q p q _ hl01 d01
  have y12 := X.dist_Q q r _ hl12 d12
  have y20 := X.dist_Q r p _ hl20 d20
  refine ratSimTile_of_sq X.R _ σ k hk ?_ ?_ ?_
  · show dist (pt (sm X.ρ p)) (pt (sm X.ρ q)) ^ 2 = _
    rw [y01, m01e, e01]; push_cast; ring
  · show dist (pt (sm X.ρ q)) (pt (sm X.ρ r)) ^ 2 = _
    rw [y12, m12e, e12]; push_cast; ring
  · show dist (pt (sm X.ρ r)) (pt (sm X.ρ p)) ^ 2 = _
    rw [y20, m20e, e20]; push_cast; ring

theorem dsqX_AB (X : Ctx) : dsq (F4_A X.s X.c) (F4_B X.s X.c) = 16 * X.s ^ 4 * X.c ^ 2 * ((lAB X.a0 : ℚ) : ℝ) ^ 2 := by
  rw [dsq_AB X.s X.c X.s_pos X.hcs]
  have hs := X.s_pos
  have e : ((lAB X.a0 : ℚ) : ℝ) = (1) / (1) := by
    unfold lAB
    have h2 : (X.a0 : ℝ) = 2 * X.s := by unfold Ctx.s; ring
    push_cast
    try rw [h2]
    field_simp
    try ring
  rw [e]

theorem lpos_AB (X : Ctx) : 0 ≤ ((lAB X.a0 : ℚ) : ℝ) := by
  have h0 : (0 : ℝ) < X.a0 := by exact_mod_cast X.ha0q
  have h1 : (X.a0 : ℝ) < 1 := by exact_mod_cast X.ha1q
  unfold lAB
  push_cast
  have h3 : (0:ℝ) < 1 - (X.a0:ℝ)^2 := by nlinarith
  first | positivity | (apply div_nonneg <;> nlinarith [sq_nonneg ((X.a0:ℝ)^2 - 1), sq_nonneg ((X.a0:ℝ)^2 - 1/2), pow_pos h0 2, pow_pos h0 4, pow_pos h3 2, pow_pos h3 3, mul_pos h0 h3, mul_pos (pow_pos h0 2) h3, mul_pos (pow_pos h0 4) h3, sq_nonneg ((X.a0:ℝ)^4 - (X.a0:ℝ)^2)])

theorem dsqX_BC (X : Ctx) : dsq (F4_B X.s X.c) (F4_C X.s X.c) = 16 * X.s ^ 4 * X.c ^ 2 * ((lBC X.a0 : ℚ) : ℝ) ^ 2 := by
  rw [dsq_BC X.s X.c X.s_pos X.hcs]
  have hs := X.s_pos
  have e : ((lBC X.a0 : ℚ) : ℝ) = (2*X.s) / (1) := by
    unfold lBC
    have h2 : (X.a0 : ℝ) = 2 * X.s := by unfold Ctx.s; ring
    push_cast
    try rw [h2]
    field_simp
    try ring
  rw [e]

theorem lpos_BC (X : Ctx) : 0 ≤ ((lBC X.a0 : ℚ) : ℝ) := by
  have h0 : (0 : ℝ) < X.a0 := by exact_mod_cast X.ha0q
  have h1 : (X.a0 : ℝ) < 1 := by exact_mod_cast X.ha1q
  unfold lBC
  push_cast
  have h3 : (0:ℝ) < 1 - (X.a0:ℝ)^2 := by nlinarith
  first | positivity | (apply div_nonneg <;> nlinarith [sq_nonneg ((X.a0:ℝ)^2 - 1), sq_nonneg ((X.a0:ℝ)^2 - 1/2), pow_pos h0 2, pow_pos h0 4, pow_pos h3 2, pow_pos h3 3, mul_pos h0 h3, mul_pos (pow_pos h0 2) h3, mul_pos (pow_pos h0 4) h3, sq_nonneg ((X.a0:ℝ)^4 - (X.a0:ℝ)^2)])

theorem dsqX_CA (X : Ctx) : dsq (F4_C X.s X.c) (F4_A X.s X.c) = 16 * X.s ^ 4 * X.c ^ 2 * ((lCA X.a0 : ℚ) : ℝ) ^ 2 := by
  rw [dsq_CA X.s X.c X.s_pos X.hcs]
  have hs := X.s_pos
  have e : ((lCA X.a0 : ℚ) : ℝ) = (1 - 4*X.s^2) / (1) := by
    unfold lCA
    have h2 : (X.a0 : ℝ) = 2 * X.s := by unfold Ctx.s; ring
    push_cast
    try rw [h2]
    field_simp
    try ring
  rw [e]

theorem lpos_CA (X : Ctx) : 0 ≤ ((lCA X.a0 : ℚ) : ℝ) := by
  have h0 : (0 : ℝ) < X.a0 := by exact_mod_cast X.ha0q
  have h1 : (X.a0 : ℝ) < 1 := by exact_mod_cast X.ha1q
  unfold lCA
  push_cast
  have h3 : (0:ℝ) < 1 - (X.a0:ℝ)^2 := by nlinarith
  first | positivity | (apply div_nonneg <;> nlinarith [sq_nonneg ((X.a0:ℝ)^2 - 1), sq_nonneg ((X.a0:ℝ)^2 - 1/2), pow_pos h0 2, pow_pos h0 4, pow_pos h3 2, pow_pos h3 3, mul_pos h0 h3, mul_pos (pow_pos h0 2) h3, mul_pos (pow_pos h0 4) h3, sq_nonneg ((X.a0:ℝ)^4 - (X.a0:ℝ)^2)])

theorem dsqX_CD (X : Ctx) : dsq (F4_C X.s X.c) (F4_D X.s X.c) = 16 * X.s ^ 4 * X.c ^ 2 * ((lCD X.a0 : ℚ) : ℝ) ^ 2 := by
  rw [dsq_CD X.s X.c X.s_pos X.hcs]
  have hs := X.s_pos
  have e : ((lCD X.a0 : ℚ) : ℝ) = (16*X.s^4 - 8*X.s^2 + 1) / (2*X.s) := by
    unfold lCD
    have h2 : (X.a0 : ℝ) = 2 * X.s := by unfold Ctx.s; ring
    push_cast
    try rw [h2]
    field_simp
    try ring
  rw [e]

theorem lpos_CD (X : Ctx) : 0 ≤ ((lCD X.a0 : ℚ) : ℝ) := by
  have h0 : (0 : ℝ) < X.a0 := by exact_mod_cast X.ha0q
  have h1 : (X.a0 : ℝ) < 1 := by exact_mod_cast X.ha1q
  unfold lCD
  push_cast
  have h3 : (0:ℝ) < 1 - (X.a0:ℝ)^2 := by nlinarith
  first | positivity | (apply div_nonneg <;> nlinarith [sq_nonneg ((X.a0:ℝ)^2 - 1), sq_nonneg ((X.a0:ℝ)^2 - 1/2), pow_pos h0 2, pow_pos h0 4, pow_pos h3 2, pow_pos h3 3, mul_pos h0 h3, mul_pos (pow_pos h0 2) h3, mul_pos (pow_pos h0 4) h3, sq_nonneg ((X.a0:ℝ)^4 - (X.a0:ℝ)^2)])

theorem dsqX_DA (X : Ctx) : dsq (F4_D X.s X.c) (F4_A X.s X.c) = 16 * X.s ^ 4 * X.c ^ 2 * ((lDA X.a0 : ℚ) : ℝ) ^ 2 := by
  rw [dsq_DA X.s X.c X.s_pos X.hcs]
  have hs := X.s_pos
  have e : ((lDA X.a0 : ℚ) : ℝ) = (1 - 4*X.s^2) / (2*X.s) := by
    unfold lDA
    have h2 : (X.a0 : ℝ) = 2 * X.s := by unfold Ctx.s; ring
    push_cast
    try rw [h2]
    field_simp
    try ring
  rw [e]

theorem lpos_DA (X : Ctx) : 0 ≤ ((lDA X.a0 : ℚ) : ℝ) := by
  have h0 : (0 : ℝ) < X.a0 := by exact_mod_cast X.ha0q
  have h1 : (X.a0 : ℝ) < 1 := by exact_mod_cast X.ha1q
  unfold lDA
  push_cast
  have h3 : (0:ℝ) < 1 - (X.a0:ℝ)^2 := by nlinarith
  first | positivity | (apply div_nonneg <;> nlinarith [sq_nonneg ((X.a0:ℝ)^2 - 1), sq_nonneg ((X.a0:ℝ)^2 - 1/2), pow_pos h0 2, pow_pos h0 4, pow_pos h3 2, pow_pos h3 3, mul_pos h0 h3, mul_pos (pow_pos h0 2) h3, mul_pos (pow_pos h0 4) h3, sq_nonneg ((X.a0:ℝ)^4 - (X.a0:ℝ)^2)])

theorem dsqX_DE (X : Ctx) : dsq (F4_D X.s X.c) (F4_E X.s X.c) = 16 * X.s ^ 4 * X.c ^ 2 * ((lDE X.a0 : ℚ) : ℝ) ^ 2 := by
  rw [dsq_DE X.s X.c X.s_pos X.hcs]
  have hs := X.s_pos
  have e : ((lDE X.a0 : ℚ) : ℝ) = (1 - 4*X.s^2) / (4*X.s^2) := by
    unfold lDE
    have h2 : (X.a0 : ℝ) = 2 * X.s := by unfold Ctx.s; ring
    push_cast
    try rw [h2]
    field_simp
    try ring
  rw [e]

theorem lpos_DE (X : Ctx) : 0 ≤ ((lDE X.a0 : ℚ) : ℝ) := by
  have h0 : (0 : ℝ) < X.a0 := by exact_mod_cast X.ha0q
  have h1 : (X.a0 : ℝ) < 1 := by exact_mod_cast X.ha1q
  unfold lDE
  push_cast
  have h3 : (0:ℝ) < 1 - (X.a0:ℝ)^2 := by nlinarith
  first | positivity | (apply div_nonneg <;> nlinarith [sq_nonneg ((X.a0:ℝ)^2 - 1), sq_nonneg ((X.a0:ℝ)^2 - 1/2), pow_pos h0 2, pow_pos h0 4, pow_pos h3 2, pow_pos h3 3, mul_pos h0 h3, mul_pos (pow_pos h0 2) h3, mul_pos (pow_pos h0 4) h3, sq_nonneg ((X.a0:ℝ)^4 - (X.a0:ℝ)^2)])

theorem dsqX_EA (X : Ctx) : dsq (F4_E X.s X.c) (F4_A X.s X.c) = 16 * X.s ^ 4 * X.c ^ 2 * ((lEA X.a0 : ℚ) : ℝ) ^ 2 := by
  rw [dsq_EA X.s X.c X.s_pos X.hcs]
  have hs := X.s_pos
  have e : ((lEA X.a0 : ℚ) : ℝ) = (16*X.s^4 - 8*X.s^2 + 1) / (4*X.s^2) := by
    unfold lEA
    have h2 : (X.a0 : ℝ) = 2 * X.s := by unfold Ctx.s; ring
    push_cast
    try rw [h2]
    field_simp
    try ring
  rw [e]

theorem lpos_EA (X : Ctx) : 0 ≤ ((lEA X.a0 : ℚ) : ℝ) := by
  have h0 : (0 : ℝ) < X.a0 := by exact_mod_cast X.ha0q
  have h1 : (X.a0 : ℝ) < 1 := by exact_mod_cast X.ha1q
  unfold lEA
  push_cast
  have h3 : (0:ℝ) < 1 - (X.a0:ℝ)^2 := by nlinarith
  first | positivity | (apply div_nonneg <;> nlinarith [sq_nonneg ((X.a0:ℝ)^2 - 1), sq_nonneg ((X.a0:ℝ)^2 - 1/2), pow_pos h0 2, pow_pos h0 4, pow_pos h3 2, pow_pos h3 3, mul_pos h0 h3, mul_pos (pow_pos h0 2) h3, mul_pos (pow_pos h0 4) h3, sq_nonneg ((X.a0:ℝ)^4 - (X.a0:ℝ)^2)])

theorem dsqX_CF (X : Ctx) : dsq (F4_C X.s X.c) (F4_F X.s X.c) = 16 * X.s ^ 4 * X.c ^ 2 * ((lCF X.a0 : ℚ) : ℝ) ^ 2 := by
  rw [dsq_CF X.s X.c X.s_pos X.hcs]
  have hs := X.s_pos
  have e : ((lCF X.a0 : ℚ) : ℝ) = (16*X.s^4 - 8*X.s^2 + 1) / (4*X.s^2) := by
    unfold lCF
    have h2 : (X.a0 : ℝ) = 2 * X.s := by unfold Ctx.s; ring
    push_cast
    try rw [h2]
    field_simp
    try ring
  rw [e]

theorem lpos_CF (X : Ctx) : 0 ≤ ((lCF X.a0 : ℚ) : ℝ) := by
  have h0 : (0 : ℝ) < X.a0 := by exact_mod_cast X.ha0q
  have h1 : (X.a0 : ℝ) < 1 := by exact_mod_cast X.ha1q
  unfold lCF
  push_cast
  have h3 : (0:ℝ) < 1 - (X.a0:ℝ)^2 := by nlinarith
  first | positivity | (apply div_nonneg <;> nlinarith [sq_nonneg ((X.a0:ℝ)^2 - 1), sq_nonneg ((X.a0:ℝ)^2 - 1/2), pow_pos h0 2, pow_pos h0 4, pow_pos h3 2, pow_pos h3 3, mul_pos h0 h3, mul_pos (pow_pos h0 2) h3, mul_pos (pow_pos h0 4) h3, sq_nonneg ((X.a0:ℝ)^4 - (X.a0:ℝ)^2)])

theorem dsqX_FD (X : Ctx) : dsq (F4_F X.s X.c) (F4_D X.s X.c) = 16 * X.s ^ 4 * X.c ^ 2 * ((lFD X.a0 : ℚ) : ℝ) ^ 2 := by
  rw [dsq_FD X.s X.c X.s_pos X.hcs]
  have hs := X.s_pos
  have e : ((lFD X.a0 : ℚ) : ℝ) = (-64*X.s^6 + 48*X.s^4 - 12*X.s^2 + 1) / (4*X.s^2) := by
    unfold lFD
    have h2 : (X.a0 : ℝ) = 2 * X.s := by unfold Ctx.s; ring
    push_cast
    try rw [h2]
    field_simp
    try ring
  rw [e]

theorem lpos_FD (X : Ctx) : 0 ≤ ((lFD X.a0 : ℚ) : ℝ) := by
  have h0 : (0 : ℝ) < X.a0 := by exact_mod_cast X.ha0q
  have h1 : (X.a0 : ℝ) < 1 := by exact_mod_cast X.ha1q
  unfold lFD
  push_cast
  have h3 : (0:ℝ) < 1 - (X.a0:ℝ)^2 := by nlinarith
  first | positivity | (apply div_nonneg <;> nlinarith [sq_nonneg ((X.a0:ℝ)^2 - 1), sq_nonneg ((X.a0:ℝ)^2 - 1/2), pow_pos h0 2, pow_pos h0 4, pow_pos h3 2, pow_pos h3 3, mul_pos h0 h3, mul_pos (pow_pos h0 2) h3, mul_pos (pow_pos h0 4) h3, sq_nonneg ((X.a0:ℝ)^4 - (X.a0:ℝ)^2)])

theorem dsqX_GB (X : Ctx) : dsq (F4_G X.s X.c) (F4_B X.s X.c) = 16 * X.s ^ 4 * X.c ^ 2 * ((lGB X.a0 : ℚ) : ℝ) ^ 2 := by
  rw [dsq_GB X.s X.c X.s_pos X.hcs]
  have hs := X.s_pos
  have e : ((lGB X.a0 : ℚ) : ℝ) = (16*X.s^4 - 4*X.s^2 + 1) / (4*X.s^2) := by
    unfold lGB
    have h2 : (X.a0 : ℝ) = 2 * X.s := by unfold Ctx.s; ring
    push_cast
    try rw [h2]
    field_simp
    try ring
  rw [e]

theorem lpos_GB (X : Ctx) : 0 ≤ ((lGB X.a0 : ℚ) : ℝ) := by
  have h0 : (0 : ℝ) < X.a0 := by exact_mod_cast X.ha0q
  have h1 : (X.a0 : ℝ) < 1 := by exact_mod_cast X.ha1q
  unfold lGB
  push_cast
  have h3 : (0:ℝ) < 1 - (X.a0:ℝ)^2 := by nlinarith
  first | positivity | (apply div_nonneg <;> nlinarith [sq_nonneg ((X.a0:ℝ)^2 - 1), sq_nonneg ((X.a0:ℝ)^2 - 1/2), pow_pos h0 2, pow_pos h0 4, pow_pos h3 2, pow_pos h3 3, mul_pos h0 h3, mul_pos (pow_pos h0 2) h3, mul_pos (pow_pos h0 4) h3, sq_nonneg ((X.a0:ℝ)^4 - (X.a0:ℝ)^2)])

theorem dsqX_GF (X : Ctx) : dsq (F4_G X.s X.c) (F4_F X.s X.c) = 16 * X.s ^ 4 * X.c ^ 2 * ((lGF X.a0 : ℚ) : ℝ) ^ 2 := by
  rw [dsq_GF X.s X.c X.s_pos X.hcs]
  have hs := X.s_pos
  have e : ((lGF X.a0 : ℚ) : ℝ) = (1) / (1) := by
    unfold lGF
    have h2 : (X.a0 : ℝ) = 2 * X.s := by unfold Ctx.s; ring
    push_cast
    try rw [h2]
    field_simp
    try ring
  rw [e]

theorem lpos_GF (X : Ctx) : 0 ≤ ((lGF X.a0 : ℚ) : ℝ) := by
  have h0 : (0 : ℝ) < X.a0 := by exact_mod_cast X.ha0q
  have h1 : (X.a0 : ℝ) < 1 := by exact_mod_cast X.ha1q
  unfold lGF
  push_cast
  have h3 : (0:ℝ) < 1 - (X.a0:ℝ)^2 := by nlinarith
  first | positivity | (apply div_nonneg <;> nlinarith [sq_nonneg ((X.a0:ℝ)^2 - 1), sq_nonneg ((X.a0:ℝ)^2 - 1/2), pow_pos h0 2, pow_pos h0 4, pow_pos h3 2, pow_pos h3 3, mul_pos h0 h3, mul_pos (pow_pos h0 2) h3, mul_pos (pow_pos h0 4) h3, sq_nonneg ((X.a0:ℝ)^4 - (X.a0:ℝ)^2)])

theorem dsqX_BF (X : Ctx) : dsq (F4_B X.s X.c) (F4_F X.s X.c) = 16 * X.s ^ 4 * X.c ^ 2 * ((lBF X.a0 : ℚ) : ℝ) := by
  rw [dsq_BF X.s X.c X.s_pos X.hcs]
  have hs := X.s_pos
  have e : ((lBF X.a0 : ℚ) : ℝ) = (512*X.s^8 - 320*X.s^6 + 112*X.s^4 - 16*X.s^2 + 1) / (16*X.s^4) := by
    unfold lBF
    have h2 : (X.a0 : ℝ) = 2 * X.s := by unfold Ctx.s; ring
    push_cast
    try rw [h2]
    field_simp
    try ring
  rw [e]; ring

theorem dsqX_FC (X : Ctx) : dsq (F4_F X.s X.c) (F4_C X.s X.c) = 16 * X.s ^ 4 * X.c ^ 2 * ((lFC X.a0 : ℚ) : ℝ) ^ 2 := by
  rw [dsq_FC X.s X.c X.s_pos X.hcs]
  have hs := X.s_pos
  have e : ((lFC X.a0 : ℚ) : ℝ) = (16*X.s^4 - 8*X.s^2 + 1) / (4*X.s^2) := by
    unfold lFC
    have h2 : (X.a0 : ℝ) = 2 * X.s := by unfold Ctx.s; ring
    push_cast
    try rw [h2]
    field_simp
    try ring
  rw [e]

theorem lpos_FC (X : Ctx) : 0 ≤ ((lFC X.a0 : ℚ) : ℝ) := by
  have h0 : (0 : ℝ) < X.a0 := by exact_mod_cast X.ha0q
  have h1 : (X.a0 : ℝ) < 1 := by exact_mod_cast X.ha1q
  unfold lFC
  push_cast
  have h3 : (0:ℝ) < 1 - (X.a0:ℝ)^2 := by nlinarith
  first | positivity | (apply div_nonneg <;> nlinarith [sq_nonneg ((X.a0:ℝ)^2 - 1), sq_nonneg ((X.a0:ℝ)^2 - 1/2), pow_pos h0 2, pow_pos h0 4, pow_pos h3 2, pow_pos h3 3, mul_pos h0 h3, mul_pos (pow_pos h0 2) h3, mul_pos (pow_pos h0 4) h3, sq_nonneg ((X.a0:ℝ)^4 - (X.a0:ℝ)^2)])

theorem dsqX_BE (X : Ctx) : dsq (F4_B X.s X.c) (F4_E X.s X.c) = 16 * X.s ^ 4 * X.c ^ 2 * ((lBE X.a0 : ℚ) : ℝ) ^ 2 := by
  rw [dsq_BE X.s X.c X.s_pos X.hcs]
  have hs := X.s_pos
  have e : ((lBE X.a0 : ℚ) : ℝ) = (16*X.s^4 - 4*X.s^2 + 1) / (4*X.s^2) := by
    unfold lBE
    have h2 : (X.a0 : ℝ) = 2 * X.s := by unfold Ctx.s; ring
    push_cast
    try rw [h2]
    field_simp
    try ring
  rw [e]

theorem lpos_BE (X : Ctx) : 0 ≤ ((lBE X.a0 : ℚ) : ℝ) := by
  have h0 : (0 : ℝ) < X.a0 := by exact_mod_cast X.ha0q
  have h1 : (X.a0 : ℝ) < 1 := by exact_mod_cast X.ha1q
  unfold lBE
  push_cast
  have h3 : (0:ℝ) < 1 - (X.a0:ℝ)^2 := by nlinarith
  first | positivity | (apply div_nonneg <;> nlinarith [sq_nonneg ((X.a0:ℝ)^2 - 1), sq_nonneg ((X.a0:ℝ)^2 - 1/2), pow_pos h0 2, pow_pos h0 4, pow_pos h3 2, pow_pos h3 3, mul_pos h0 h3, mul_pos (pow_pos h0 2) h3, mul_pos (pow_pos h0 4) h3, sq_nonneg ((X.a0:ℝ)^4 - (X.a0:ℝ)^2)])

theorem dsqX_GE (X : Ctx) : dsq (F4_G X.s X.c) (F4_E X.s X.c) = 16 * X.s ^ 4 * X.c ^ 2 * ((lGE X.a0 : ℚ) : ℝ) ^ 2 := by
  rw [dsq_GE X.s X.c X.s_pos X.hcs]
  have hs := X.s_pos
  have e : ((lGE X.a0 : ℚ) : ℝ) = (-32*X.s^6 + 24*X.s^4 - 6*X.s^2 + 1) / (2*X.s^2) := by
    unfold lGE
    have h2 : (X.a0 : ℝ) = 2 * X.s := by unfold Ctx.s; ring
    push_cast
    try rw [h2]
    field_simp
    try ring
  rw [e]

theorem lpos_GE (X : Ctx) : 0 ≤ ((lGE X.a0 : ℚ) : ℝ) := by
  have h0 : (0 : ℝ) < X.a0 := by exact_mod_cast X.ha0q
  have h1 : (X.a0 : ℝ) < 1 := by exact_mod_cast X.ha1q
  unfold lGE
  push_cast
  have h3 : (0:ℝ) < 1 - (X.a0:ℝ)^2 := by nlinarith
  first | positivity | (apply div_nonneg <;> nlinarith [sq_nonneg ((X.a0:ℝ)^2 - 1), sq_nonneg ((X.a0:ℝ)^2 - 1/2), pow_pos h0 2, pow_pos h0 4, pow_pos h3 2, pow_pos h3 3, mul_pos h0 h3, mul_pos (pow_pos h0 2) h3, mul_pos (pow_pos h0 4) h3, sq_nonneg ((X.a0:ℝ)^4 - (X.a0:ℝ)^2)])


theorem dsq_comm' (p q : P2) : dsq p q = dsq q p := by simp only [dsq]; ring

theorem rot0 : (finRotate 3) 0 = 1 := by decide
theorem rot1 : (finRotate 3) 1 = 2 := by decide
theorem rot2 : (finRotate 3) 2 = 0 := by decide
theorem sw02_0 : (Equiv.swap (0 : Fin 3) 2) 0 = 2 := by decide
theorem sw02_1 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
theorem sw02_2 : (Equiv.swap (0 : Fin 3) 2) 2 = 0 := by decide
theorem sw01_0 : (Equiv.swap (0 : Fin 3) 1) 0 = 1 := by decide
theorem sw01_1 : (Equiv.swap (0 : Fin 3) 1) 1 = 0 := by decide
theorem sw01_2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide

theorem Rd10 : dist (X.R.Δ.pts 1) (X.R.Δ.pts 0) = (1 : ℚ) * X.R.c := by rw [dist_comm]; exact X.Rd01
theorem Rd21 : dist (X.R.Δ.pts 2) (X.R.Δ.pts 1) = X.a0 * X.R.c := by rw [dist_comm]; exact X.Rd12
theorem Rd02 : dist (X.R.Δ.pts 0) (X.R.Δ.pts 2) = (1 - X.a0 ^ 2 : ℚ) * X.R.c := by rw [dist_comm]; exact X.Rd20

theorem tile0 : RatSimTile X.R.Δ (tri (sm X.ρ (F4_A X.s X.c)) (sm X.ρ (F4_B X.s X.c)) (sm X.ρ (F4_C X.s X.c))
    (tri_sm_pos X.ρ_pos.ne' (F4_pos X.s X.c X.s_pos X.s_lt X.c_pos 0))) :=
  X.tile_of (F4_pos X.s X.c X.s_pos X.s_lt X.c_pos 0) 1 1 one_pos (lAB X.a0) (lBC X.a0) (lCA X.a0) 1 X.a0 (1 - X.a0 ^ 2)
    (lpos_AB X) (lpos_BC X) (lpos_CA X) (dsqX_AB X) (dsqX_BC X) (dsqX_CA X) X.Rd01 X.Rd12 X.Rd20
    (by unfold lAB; ring) (by unfold lBC; ring) (by unfold lCA; ring)

theorem tile1 : RatSimTile X.R.Δ (tri (sm X.ρ (F4_A X.s X.c)) (sm X.ρ (F4_C X.s X.c)) (sm X.ρ (F4_D X.s X.c))
    (tri_sm_pos X.ρ_pos.ne' (F4_pos X.s X.c X.s_pos X.s_lt X.c_pos 1))) := by
  have h0 := X.a0; have ha : (0 : ℚ) < X.a0 := X.ha0q
  have hb : (0 : ℚ) < 1 - X.a0 ^ 2 := by nlinarith [X.ha1q]
  refine X.tile_of (F4_pos X.s X.c X.s_pos X.s_lt X.c_pos 1) (finRotate 3) ((1 - X.a0 ^ 2) / X.a0) (div_pos hb ha)
    (lCA X.a0) (lCD X.a0) (lDA X.a0) X.a0 (1 - X.a0 ^ 2) 1
    (lpos_CA X) (lpos_CD X) (lpos_DA X) (by rw [dsq_comm']; exact dsqX_CA X) (dsqX_CD X) (dsqX_DA X)
    (by rw [rot0, rot1]; exact X.Rd12) (by rw [rot1, rot2]; exact X.Rd20) (by rw [rot2, rot0]; exact X.Rd01) ?_ ?_ ?_
  · unfold lCA; field_simp
  · unfold lCD; field_simp; ring
  · unfold lDA; field_simp

theorem tile2 : RatSimTile X.R.Δ (tri (sm X.ρ (F4_A X.s X.c)) (sm X.ρ (F4_D X.s X.c)) (sm X.ρ (F4_E X.s X.c))
    (tri_sm_pos X.ρ_pos.ne' (F4_pos X.s X.c X.s_pos X.s_lt X.c_pos 2))) := by
  have ha : (0 : ℚ) < X.a0 := X.ha0q
  have hb : (0 : ℚ) < 1 - X.a0 ^ 2 := by nlinarith [X.ha1q]
  refine X.tile_of (F4_pos X.s X.c X.s_pos X.s_lt X.c_pos 2) (Equiv.swap 0 2) ((1 - X.a0 ^ 2) / X.a0 ^ 2) (div_pos hb (by positivity))
    (lDA X.a0) (lDE X.a0) (lEA X.a0) X.a0 1 (1 - X.a0 ^ 2)
    (lpos_DA X) (lpos_DE X) (lpos_EA X) (by rw [dsq_comm']; exact dsqX_DA X) (dsqX_DE X) (dsqX_EA X)
    (by rw [sw02_0, sw02_1]; exact X.Rd21) (by rw [sw02_1, sw02_2]; exact X.Rd10) (by rw [sw02_2, sw02_0]; exact X.Rd02) ?_ ?_ ?_
  · unfold lDA; field_simp
  · unfold lDE; field_simp
  · unfold lEA; field_simp; ring

theorem tile3 : RatSimTile X.R.Δ (tri (sm X.ρ (F4_C X.s X.c)) (sm X.ρ (F4_F X.s X.c)) (sm X.ρ (F4_D X.s X.c))
    (tri_sm_pos X.ρ_pos.ne' (F4_pos X.s X.c X.s_pos X.s_lt X.c_pos 3))) := by
  have ha : (0 : ℚ) < X.a0 := X.ha0q
  have hb : (0 : ℚ) < 1 - X.a0 ^ 2 := by nlinarith [X.ha1q]
  refine X.tile_of (F4_pos X.s X.c X.s_pos X.s_lt X.c_pos 3) (Equiv.swap 0 1) ((1 - X.a0 ^ 2) ^ 2 / X.a0 ^ 2) (div_pos (by positivity) (by positivity))
    (lCF X.a0) (lFD X.a0) (lCD X.a0) 1 (1 - X.a0 ^ 2) X.a0
    (lpos_CF X) (lpos_FD X) (lpos_CD X) (dsqX_CF X) (dsqX_FD X) (by rw [dsq_comm']; exact dsqX_CD X)
    (by rw [sw01_0, sw01_1]; exact X.Rd10) (by rw [sw01_1, sw01_2]; exact X.Rd02) (by rw [sw01_2, sw01_0]; exact X.Rd21) ?_ ?_ ?_
  · unfold lCF; field_simp; ring
  · unfold lFD; field_simp; ring
  · unfold lCD; field_simp; ring

end Ctx

end Erdos634.L95C.F4
