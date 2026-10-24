-- Draft/BeesonOther1812A.lean -- Beeson, "Tiling an Equilateral Triangle" (arXiv 1812.07014v3),
-- Theorem 2 (ii), (iii), Lemma 1, Theorem 3 (i): the pure algebra from the coloring equation
-- `M(a+b+c) = 3X` and the area equation `X^2 = N a b` for a tile with `gamma = pi/3`.
-- Credit: Beeson (the statements and the printed proofs), Laczkovich (rationality of the tile,
-- Thm 3.3 of his DM 140 paper, used only as a hypothesis here), Zhang, Rosu, Paliy; the 1440 and
-- 1944 tilings are Herdt's.  The conic form of the same content, from a real dissection, is
-- `FDCConicFormPi3` / `EquilateralConic` (not rebuilt here: the hypotheses below are exactly its
-- outputs `m2 (a+b+c) = 3 S`, `S^2 = N a b`, with `M := m2`).
-- NOTE / UNAUDITED.  Written 2026-10-24.
-- Scope: the geometric input (coloring theorem, Thm 1) is a HYPOTHESIS `M (a+b+c) = 3 X`; the
-- theorems here do not by themselves say that any tiling exists.  Witnesses for every hypothesis:
-- Herdt's 1440 (tile (5,8,7), M = 36) and 1944 (tile (3,8,7), M = 36).
-- Not formalized: Thm 2 (i) (the quadratic over Q(i sqrt 3) for zeta = e^{i alpha}).
-- Printed remark: Thm 3 (i) in the paper assumes the tile rational by Laczkovich Thm 3.3 (cited);
-- below that is the hypothesis `a b c` rational (equivalently integers after scaling).
import Mathlib

namespace Erdos634.Draft.BeesonOther1812A

/-- The data of Thm 2: tile sides `(a,b,c)` with `gamma = pi/3` (law of cosines), `a != b`
(`alpha != beta`), `N` tiles, coloring number `M > 0`, equilateral side `X`. -/
structure TileData (a b c N M X : ℝ) : Prop where
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  hN : 0 < N
  hM : 0 < M
  hlaw : c ^ 2 = a ^ 2 + b ^ 2 - a * b
  hab : a ≠ b
  hcol : M * (a + b + c) = 3 * X
  harea : X ^ 2 = N * a * b

namespace TileData

variable {a b c N M X : ℝ}

/-- `a+b > c`: from `(a+b)^2 - c^2 = 3ab`. -/
lemma sigma_gt (h : TileData a b c N M X) : c < a + b := by
  have := h.hlaw
  nlinarith [h.ha, h.hb, h.hc, mul_pos h.ha h.hb]

/-- the key relation `(a+b)(3N - M^2) = c(3N + M^2)`. -/
lemma key (h : TileData a b c N M X) : (a + b) * (3 * N - M ^ 2) = c * (3 * N + M ^ 2) := by
  have h1 : M ^ 2 * (a + b + c) ^ 2 = 9 * N * a * b := by
    have : (M * (a + b + c)) ^ 2 = (3 * X) ^ 2 := by rw [h.hcol]
    nlinarith [h.harea]
  have h2 : 3 * a * b = (a + b - c) * (a + b + c) := by nlinarith [h.hlaw]
  have hpos : 0 < a + b + c := by linarith [h.ha, h.hb, h.hc]
  have h3 : (a + b + c) * (M ^ 2 * (a + b + c) - 3 * N * (a + b - c)) = 0 := by
    linear_combination h1 + 3 * N * h2
  have h4 : M ^ 2 * (a + b + c) = 3 * N * (a + b - c) := by
    rcases mul_eq_zero.mp h3 with h5 | h5
    · exact absurd h5 hpos.ne'
    · linarith
  nlinarith [h4]

lemma D_pos (h : TileData a b c N M X) : 0 < 3 * N - M ^ 2 := by
  have k := h.key
  have s := h.sigma_gt
  have : 0 < c * (3 * N + M ^ 2) := mul_pos h.hc (by nlinarith [h.hN, sq_nonneg M])
  by_contra hh
  push_neg at hh
  nlinarith [h.ha, h.hb, mul_nonneg (by linarith [h.ha, h.hb] : (0:ℝ) ≤ a + b) (by linarith : (0:ℝ) ≤ -(3 * N - M ^ 2))]

/-- `((a-b) D)^2 = c^2 (9N - M^2)(N - M^2)` with `D = 3N - M^2`. -/
lemma disc (h : TileData a b c N M X) :
    ((a - b) * (3 * N - M ^ 2)) ^ 2 = c ^ 2 * ((9 * N - M ^ 2) * (N - M ^ 2)) := by
  have k := h.key
  have hl := h.hlaw
  -- 3 (a-b)^2 = 4 c^2 - (a+b)^2
  have e1 : 3 * (a - b) ^ 2 = 4 * c ^ 2 - (a + b) ^ 2 := by nlinarith [hl]
  have e2 : (a + b) ^ 2 * (3 * N - M ^ 2) ^ 2 = c ^ 2 * (3 * N + M ^ 2) ^ 2 := by
    have := congrArg (fun t => t ^ 2) k
    simpa [mul_pow] using this
  have e3 : 3 * ((a - b) * (3 * N - M ^ 2)) ^ 2
      = c ^ 2 * (4 * (3 * N - M ^ 2) ^ 2 - (3 * N + M ^ 2) ^ 2) := by
    have : 3 * ((a - b) * (3 * N - M ^ 2)) ^ 2 = 3 * (a - b) ^ 2 * (3 * N - M ^ 2) ^ 2 := by ring
    rw [this, e1]
    nlinarith [e2]
  nlinarith [e3]

/-- **Lemma 1** (as printed): `ab / c^2 = 4 M^2 N / (3N - M^2)^2`. -/
theorem lemma1 (h : TileData a b c N M X) :
    a * b / c ^ 2 = 4 * M ^ 2 * N / (3 * N - M ^ 2) ^ 2 := by
  have hD := h.D_pos
  have hc := h.hc
  have k := h.key
  have hl := h.hlaw
  rw [div_eq_div_iff (by positivity) (by positivity)]
  have e2 : (a + b) ^ 2 * (3 * N - M ^ 2) ^ 2 = c ^ 2 * (3 * N + M ^ 2) ^ 2 := by
    have := congrArg (fun t => t ^ 2) k
    simpa [mul_pow] using this
  have e4 : 3 * (a * b) = (a + b) ^ 2 - c ^ 2 := by nlinarith [hl]
  have : 3 * (a * b * (3 * N - M ^ 2) ^ 2) = 3 * (4 * M ^ 2 * N * c ^ 2) := by
    calc 3 * (a * b * (3 * N - M ^ 2) ^ 2) = (3 * (a * b)) * (3 * N - M ^ 2) ^ 2 := by ring
      _ = ((a + b) ^ 2 - c ^ 2) * (3 * N - M ^ 2) ^ 2 := by rw [e4]
      _ = c ^ 2 * (3 * N + M ^ 2) ^ 2 - c ^ 2 * (3 * N - M ^ 2) ^ 2 := by rw [sub_mul, e2]
      _ = 3 * (4 * M ^ 2 * N * c ^ 2) := by ring
  linarith

/-- **Theorem 2 (iii)**: `M^2 < N`. -/
theorem thm2_iii (h : TileData a b c N M X) : M ^ 2 < N := by
  have hD := h.D_pos
  have hd := h.disc
  have hc := h.hc
  have hne : (a - b) * (3 * N - M ^ 2) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr h.hab) hD.ne'
  have hpos : 0 < ((a - b) * (3 * N - M ^ 2)) ^ 2 := by positivity
  rw [hd] at hpos
  have hpos2 : 0 < (9 * N - M ^ 2) * (N - M ^ 2) := by
    by_contra hh
    push_neg at hh
    nlinarith [sq_nonneg c]
  have h9 : 0 < 9 * N - M ^ 2 := by linarith [hD, h.hN]
  by_contra hh
  push_neg at hh
  nlinarith

/-- **Theorem 2 (ii)**: `a/c` and `b/c` are `(1/2)(s +- r)` with `s = (3N+M^2)/(3N-M^2)` and
`r = sqrt((9N-M^2)(N-M^2)) / (3N-M^2)`, with opposite signs. -/
theorem thm2_ii (h : TileData a b c N M X) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      a / c = (1 / 2) * ((3 * N + M ^ 2) / (3 * N - M ^ 2)
        + ε * Real.sqrt ((9 * N - M ^ 2) * (N - M ^ 2)) / (3 * N - M ^ 2)) ∧
      b / c = (1 / 2) * ((3 * N + M ^ 2) / (3 * N - M ^ 2)
        - ε * Real.sqrt ((9 * N - M ^ 2) * (N - M ^ 2)) / (3 * N - M ^ 2)) := by
  have hD := h.D_pos
  have hc := h.hc
  have k := h.key
  have hd := h.disc
  have hsq : Real.sqrt ((9 * N - M ^ 2) * (N - M ^ 2)) = |(a - b) * (3 * N - M ^ 2)| / c := by
    have h1 : (9 * N - M ^ 2) * (N - M ^ 2) = (|(a - b) * (3 * N - M ^ 2)| / c) ^ 2 := by
      rw [div_pow, sq_abs, hd]; field_simp
    rw [h1]; exact Real.sqrt_sq (by positivity)
  have hs : (a + b) / c = (3 * N + M ^ 2) / (3 * N - M ^ 2) := by
    rw [div_eq_div_iff hc.ne' hD.ne']; linarith [k]
  rcases le_or_gt b a with hba | hab
  · refine ⟨1, Or.inl rfl, ?_, ?_⟩
    · rw [hsq, abs_of_nonneg (mul_nonneg (by linarith) hD.le), ← hs]
      field_simp; ring
    · rw [hsq, abs_of_nonneg (mul_nonneg (by linarith) hD.le), ← hs]
      field_simp; ring
  · refine ⟨-1, Or.inr rfl, ?_, ?_⟩
    · rw [hsq, abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith) hD.le), ← hs]
      field_simp; ring
    · rw [hsq, abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith) hD.le), ← hs]
      field_simp; ring

end TileData

/-- **Theorem 3 (i)** (integer form).  Tile with rational sides (rescaled to integers
`a b c`), `N`, `M` integers.  Then `(9N - M^2)(N - M^2)` is a perfect square (in `Z`).
Printed hypothesis not proved here: the tile is rational (Laczkovich DM 140 Thm 3.3);
the coloring number `M` is an integer by Beeson's Thm 1. -/
theorem thm3_i {a b c N M : ℤ} {X : ℝ}
    (h : TileData (a : ℝ) b c N M X) :
    ∃ k : ℤ, (9 * N - M ^ 2) * (N - M ^ 2) = k ^ 2 := by
  have hd := h.disc
  have hc : (c : ℝ) ≠ 0 := h.hc.ne'
  have hZ : ((a - b) * (3 * N - M ^ 2)) ^ 2 = c ^ 2 * ((9 * N - M ^ 2) * (N - M ^ 2)) := by
    have : (((a - b) * (3 * N - M ^ 2) : ℤ) : ℝ) ^ 2
        = ((c ^ 2 * ((9 * N - M ^ 2) * (N - M ^ 2)) : ℤ) : ℝ) := by
      push_cast; exact hd
    exact_mod_cast this
  have hc0 : c ≠ 0 := by exact_mod_cast hc
  have hdvd : c ^ 2 ∣ ((a - b) * (3 * N - M ^ 2)) ^ 2 := ⟨_, hZ⟩
  have hdvd' : c ∣ (a - b) * (3 * N - M ^ 2) := (Int.pow_dvd_pow_iff (by norm_num)).mp hdvd
  obtain ⟨k, hk⟩ := hdvd'
  refine ⟨k, ?_⟩
  have : c ^ 2 * ((9 * N - M ^ 2) * (N - M ^ 2)) = c ^ 2 * k ^ 2 := by
    rw [← hZ, hk]; ring
  exact mul_left_cancel₀ (pow_ne_zero 2 hc0) this

/-! ### Witnesses: Herdt's 1440 and 1944 tilings (tile `(5,8,7)` and `(3,8,7)`, `M = 36`). -/

theorem witness1440 : TileData (5 : ℝ) 8 7 1440 36 240 where
  ha := by norm_num
  hb := by norm_num
  hc := by norm_num
  hN := by norm_num
  hM := by norm_num
  hlaw := by norm_num
  hab := by norm_num
  hcol := by norm_num
  harea := by norm_num

theorem witness1944 : TileData (3 : ℝ) 8 7 1944 36 216 where
  ha := by norm_num
  hb := by norm_num
  hc := by norm_num
  hN := by norm_num
  hM := by norm_num
  hlaw := by norm_num
  hab := by norm_num
  hcol := by norm_num
  harea := by norm_num

/-- Lemma 1 on the 1440 tiling: `ab/c^2 = 40/49`. -/
theorem lemma1_1440 : (5 : ℝ) * 8 / 7 ^ 2 = 4 * 36 ^ 2 * 1440 / (3 * 1440 - 36 ^ 2) ^ 2 :=
  witness1440.lemma1

theorem lemma1_1944 : (3 : ℝ) * 8 / 7 ^ 2 = 4 * 36 ^ 2 * 1944 / (3 * 1944 - 36 ^ 2) ^ 2 :=
  witness1944.lemma1

theorem thm2_iii_1440 : (36 : ℝ) ^ 2 < 1440 := witness1440.thm2_iii
theorem thm2_iii_1944 : (36 : ℝ) ^ 2 < 1944 := witness1944.thm2_iii

theorem thm2_ii_1440 : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
    (5 : ℝ) / 7 = (1 / 2) * ((3 * 1440 + 36 ^ 2) / (3 * 1440 - 36 ^ 2)
      + ε * Real.sqrt ((9 * 1440 - 36 ^ 2) * (1440 - 36 ^ 2)) / (3 * 1440 - 36 ^ 2)) ∧
    (8 : ℝ) / 7 = (1 / 2) * ((3 * 1440 + 36 ^ 2) / (3 * 1440 - 36 ^ 2)
      - ε * Real.sqrt ((9 * 1440 - 36 ^ 2) * (1440 - 36 ^ 2)) / (3 * 1440 - 36 ^ 2)) :=
  witness1440.thm2_ii
theorem thm2_ii_1944 : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
    (3 : ℝ) / 7 = (1 / 2) * ((3 * 1944 + 36 ^ 2) / (3 * 1944 - 36 ^ 2)
      + ε * Real.sqrt ((9 * 1944 - 36 ^ 2) * (1944 - 36 ^ 2)) / (3 * 1944 - 36 ^ 2)) ∧
    (8 : ℝ) / 7 = (1 / 2) * ((3 * 1944 + 36 ^ 2) / (3 * 1944 - 36 ^ 2)
      - ε * Real.sqrt ((9 * 1944 - 36 ^ 2) * (1944 - 36 ^ 2)) / (3 * 1944 - 36 ^ 2)) :=
  witness1944.thm2_ii

/-- Thm 3 (i) on both tilings, with the explicit roots `1296` and `3240`. -/
theorem thm3_i_1440 : ∃ k : ℤ, (9 * (1440 : ℤ) - 36 ^ 2) * (1440 - 36 ^ 2) = k ^ 2 :=
  thm3_i (a := 5) (b := 8) (c := 7) (N := 1440) (M := 36) (X := 240) (by
    have := witness1440; push_cast; exact this)

theorem thm3_i_1944 : ∃ k : ℤ, (9 * (1944 : ℤ) - 36 ^ 2) * (1944 - 36 ^ 2) = k ^ 2 :=
  thm3_i (a := 3) (b := 8) (c := 7) (N := 1944) (M := 36) (X := 216) (by
    have := witness1944; push_cast; exact this)

theorem sq_1440 : (9 * (1440 : ℤ) - 36 ^ 2) * (1440 - 36 ^ 2) = 1296 ^ 2 := by norm_num
theorem sq_1944 : (9 * (1944 : ℤ) - 36 ^ 2) * (1944 - 36 ^ 2) = 3240 ^ 2 := by norm_num

end Erdos634.Draft.BeesonOther1812A

#print axioms Erdos634.Draft.BeesonOther1812A.TileData.thm2_ii
#print axioms Erdos634.Draft.BeesonOther1812A.TileData.thm2_iii
#print axioms Erdos634.Draft.BeesonOther1812A.TileData.lemma1
#print axioms Erdos634.Draft.BeesonOther1812A.thm3_i
#print axioms Erdos634.Draft.BeesonOther1812A.thm3_i_1440
#print axioms Erdos634.Draft.BeesonOther1812A.thm3_i_1944
