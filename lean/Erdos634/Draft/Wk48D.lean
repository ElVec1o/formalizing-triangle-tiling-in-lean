import Erdos634.Draft.Wk48A

/-!
# Wk48D: the strip of `m` congruent trapezoids along a side (DCG 19 Lemma 7, atom G1)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
Frame: `O = V_i`, `u` = unit direction of the bases (parallel to `V_{i-1} V_i`), `v` = unit normal towards the inner side, `c = cot gamma`,
`h` = height, `b` = long base, `b - 2 h c > 0` = short base.  The leg vector is `d = h c u + h v` (so `V_{i+1} = O + m d`, `P_j = O + j d`), and
`T_j = frImg (O + j d) u v (trapCoords c b h)` for `j = 0, ..., m - 1`: `T_j` has the leg `P_j P_{j+1}`, long base `P_j -> P_j + b u`, short base
`P_{j+1} -> P_{j+1} + (b - 2 h c) u`.  These are exactly the zig-zag vertices `U_1 = O + b u`, `W_j = P_j + (b - 2hc) u`, `X_j = P_j + b u`.
Facts: each `T_j` is a symmetric trapezoid (`isSymTrap_T`), the `T_j` have pairwise disjoint interiors (`T_disjoint`), and the strip
`S = ⋃ T_j` has `TrapDec` with `m` pieces (`strip_trapDec`).
-/

namespace Erdos634.Draft.Wk48

open Erdos634.Geometry Erdos634.Draft.Wk38
open scoped RealInnerProductSpace

/-- the frame data of a strip -/
structure StripData where
  O : Plane
  u : Plane
  v : Plane
  c : ℝ
  b : ℝ
  h : ℝ
  hu : ‖u‖ = 1
  hv : ‖v‖ = 1
  huv : ⟪u, v⟫ = 0
  hh : 0 < h
  hb : 0 < b
  ht : 0 < b - 2 * h * c

namespace StripData

variable (S : StripData)

/-- the leg vector `h c u + h v` -/
noncomputable def d : Plane := (S.h * S.c) • S.u + S.h • S.v

/-- the `j`-th trapezoid, `j = 0, ..., m - 1` -/
def T (j : ℕ) : Set Plane := frImg (S.O + (j : ℝ) • S.d) S.u S.v (trapCoords S.c S.b S.h)

/-- the strip -/
def strip (m : ℕ) : Set Plane := ⋃ j ∈ Finset.range m, S.T j

theorem inner_v_d : ⟪S.v, S.d⟫ = S.h := by
  have h1 : ⟪S.v, S.v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, S.hv]; norm_num
  have h2 : ⟪S.v, S.u⟫ = 0 := by rw [real_inner_comm]; exact S.huv
  unfold d
  rw [inner_add_right, inner_smul_right, inner_smul_right, h1, h2]; ring

theorem T_bounds {j : ℕ} {z : Plane} (hz : z ∈ S.T j) :
    ⟪S.v, S.O⟫ + (j : ℝ) * S.h ≤ ⟪S.v, z⟫ ∧ ⟪S.v, z⟫ ≤ ⟪S.v, S.O⟫ + ((j : ℝ) + 1) * S.h := by
  obtain ⟨q, hq, rfl⟩ := hz
  have h1 : ⟪S.v, S.v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, S.hv]; norm_num
  have h2 : ⟪S.v, S.u⟫ = 0 := by rw [real_inner_comm]; exact S.huv
  have e : ⟪S.v, S.O + (j : ℝ) • S.d + q.1 • S.u + q.2 • S.v⟫ = ⟪S.v, S.O⟫ + (j : ℝ) * S.h + q.2 := by
    rw [inner_add_right, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_right, S.inner_v_d, h1, h2]; ring
  rw [e]
  obtain ⟨h0, hh, -, -⟩ := hq
  constructor <;> nlinarith

theorem isSymTrap_T (γ δ : ℝ) (hc : S.c = cotR γ ∨ S.c = cotR δ) (j : ℕ) : IsSymTrap γ δ (S.T j) :=
  ⟨S.O + (j : ℝ) • S.d, S.u, S.v, S.b, S.h, S.c, S.hu, S.hv, S.huv, hc, S.hh, S.hb, S.ht, rfl⟩

theorem T_disjoint (hv0 : S.v ≠ 0) {j j' : ℕ} (hj : j < j') : Disjoint (interior (S.T j)) (interior (S.T j')) := by
  refine disjoint_interior_of_halfplanes hv0 (r := ⟪S.v, S.O⟫ + ((j : ℝ) + 1) * S.h) ?_ ?_
  · intro z hz; exact (S.T_bounds hz).2
  · intro z hz
    have := (S.T_bounds hz).1
    have hjj : ((j : ℝ) + 1) ≤ j' := by exact_mod_cast hj
    show ⟪S.v, S.O⟫ + ((j : ℝ) + 1) * S.h ≤ ⟪S.v, z⟫
    nlinarith [S.hh]

theorem strip_trapDec (γ δ : ℝ) (hc : S.c = cotR γ ∨ S.c = cotR δ) (m : ℕ) : TrapDec γ δ (S.strip m) m := by
  classical
  have hv0 : S.v ≠ 0 := by intro h; have := S.hv; rw [h] at this; simp at this
  refine ⟨(Finset.range m).image S.T, ?_, ?_, ?_, ?_⟩
  · exact (Finset.card_image_le).trans (by simp)
  · intro T hT
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hT
    exact S.isSymTrap_T γ δ hc j
  · ext z; simp [strip]
  · intro T hT T' hT' hne
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨j', -, rfl⟩ := Finset.mem_image.mp hT'
    rcases lt_trichotomy j j' with h | h | h
    · exact S.T_disjoint hv0 h
    · exact absurd (by rw [h]) hne
    · exact (S.T_disjoint hv0 h).symm

end StripData

end Erdos634.Draft.Wk48
