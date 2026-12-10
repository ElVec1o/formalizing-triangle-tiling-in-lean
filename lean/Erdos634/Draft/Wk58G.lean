import Erdos634.Draft.Wk58F

/-!
# Wk58G: the spiral fan `T_i = (Z_i, Z_{i+1}, E)`: sector cover and separation (DCG 48 (2012), Theorem 2.1 (v) existence)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, p. 335, Fig. 1: "the convex polygon `V_0, ..., V_{k-1}, W, V_0` is tiled by `k` triangles");
the sector argument below replaces the polar cover of the print.

Abstract (no polygon): `E` a point, `z_0 = (x, y)`, `q, d > 0`, `z_i = q^i Rot(i d) z_0`, `Z_i = E + z_i`, `g_i(p) = cross2 z_i (p - E)`.
* `fan_pos`: `T_i = triOf (Z_i) (Z_{i+1}) E` is positively oriented (`cross2 = q^{2i+1} sin d |z_0|^2`).
* `mem_fanTri`: `p in T_i  <->  0 <= cross2 (Z_{i+1} - Z_i) (p - Z_i)  and  g_{i+1}(p) <= 0  and  0 <= g_i(p)`.
* `sector`: if `k d = pi`, `g_0(p) >= 0` and `p` is on the inner side of every line `Z_i Z_{i+1}` (`i < k`), then `p in T_i` for some `i < k`.
* `fan_sub_pos`: `T_i subset {g_0 >= 0}` (`i < k`);  `fan_sep`: `T_i`, `T_j` have disjoint interiors (`i < j < k`).
-/

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.CertCoord Erdos634.Draft.Wk36

namespace Erdos634.Draft.Wk58

/-- coordinates of `z_i = q^i Rot(i d) (x, y)`. -/
noncomputable def zX (q d x y : ℝ) (i : ℕ) : ℝ := q ^ i * (Real.cos (i * d) * x - Real.sin (i * d) * y)
noncomputable def zY (q d x y : ℝ) (i : ℕ) : ℝ := q ^ i * (Real.sin (i * d) * x + Real.cos (i * d) * y)

theorem zXY_cross (q d x y : ℝ) (i j : ℕ) :
    zX q d x y i * zY q d x y j - zY q d x y i * zX q d x y j = q ^ (i + j) * Real.sin (j * d - i * d) * (x ^ 2 + y ^ 2) := by
  unfold zX zY
  rw [Real.sin_sub, pow_add]
  ring

/-- the spiral points `Z_i = E + z_i`. -/
noncomputable def Zp (E : Plane) (q d x y : ℝ) (i : ℕ) : Plane := mkPt (E 0 + zX q d x y i) (E 1 + zY q d x y i)

/-- `g_i(p) = cross2 z_i (p - E)`. -/
noncomputable def gF (E : Plane) (q d x y : ℝ) (i : ℕ) (p : Plane) : ℝ := zX q d x y i * (p 1 - E 1) - zY q d x y i * (p 0 - E 0)

theorem fan_pos (E : Plane) {q d x y : ℝ} (hq : 0 < q) (hd0 : 0 < d) (hd1 : d < Real.pi) (hz : 0 < x ^ 2 + y ^ 2) (i : ℕ) :
    0 < cross2 (Zp E q d x y (i + 1) - Zp E q d x y i) (E - Zp E q d x y i) := by
  have h := zXY_cross q d x y i (i + 1)
  have e : ((i + 1 : ℕ) : ℝ) * d - i * d = d := by push_cast; ring
  rw [e] at h
  have hs : 0 < Real.sin d := Real.sin_pos_of_pos_of_lt_pi hd0 hd1
  have hp : 0 < q ^ (i + (i + 1)) * Real.sin d * (x ^ 2 + y ^ 2) := by positivity
  have : cross2 (Zp E q d x y (i + 1) - Zp E q d x y i) (E - Zp E q d x y i) =
      zX q d x y i * zY q d x y (i + 1) - zY q d x y i * zX q d x y (i + 1) := by
    unfold cross2 Zp
    simp only [PiLp.sub_apply, mkPt_zero, mkPt_one]
    ring
  rw [this, h]; exact hp

/-- the fan triangle `T_i = (Z_i, Z_{i+1}, E)`. -/
noncomputable def fanTri (E : Plane) {q d x y : ℝ} (hq : 0 < q) (hd0 : 0 < d) (hd1 : d < Real.pi) (hz : 0 < x ^ 2 + y ^ 2) (i : ℕ) : Tri :=
  triOf (Zp E q d x y i) (Zp E q d x y (i + 1)) E (fan_pos E hq hd0 hd1 hz i)

theorem mem_fanTri (E : Plane) {q d x y : ℝ} (hq : 0 < q) (hd0 : 0 < d) (hd1 : d < Real.pi) (hz : 0 < x ^ 2 + y ^ 2) (i : ℕ) (p : Plane) :
    p ∈ (fanTri E hq hd0 hd1 hz i).carrier ↔
      0 ≤ cross2 (Zp E q d x y (i + 1) - Zp E q d x y i) (p - Zp E q d x y i) ∧ gF E q d x y (i + 1) p ≤ 0 ∧ 0 ≤ gF E q d x y i p := by
  unfold fanTri
  rw [triOf_carrier]
  have e2 : cross2 (E - Zp E q d x y (i + 1)) (p - Zp E q d x y (i + 1)) = -gF E q d x y (i + 1) p := by
    unfold cross2 Zp gF
    simp only [PiLp.sub_apply, mkPt_zero, mkPt_one]
    ring
  have e3 : cross2 (Zp E q d x y i - E) (p - E) = gF E q d x y i p := by
    unfold cross2 Zp gF
    simp only [PiLp.sub_apply, mkPt_zero, mkPt_one]
    ring
  rw [e2, e3]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, h3⟩

theorem gF_k (E : Plane) {q d x y : ℝ} {k : ℕ} (hkd : (k : ℝ) * d = Real.pi) (p : Plane) :
    gF E q d x y k p = -(q ^ k) * gF E q d x y 0 p := by
  unfold gF zX zY
  rw [hkd, Real.cos_pi, Real.sin_pi]
  simp
  ring

theorem sector (E : Plane) {q d x y : ℝ} (hq : 0 < q) (hd0 : 0 < d) (hd1 : d < Real.pi) (hz : 0 < x ^ 2 + y ^ 2) {k : ℕ}
    (hkd : (k : ℝ) * d = Real.pi) (p : Plane) (h0 : 0 ≤ gF E q d x y 0 p)
    (hin : ∀ i < k, 0 ≤ cross2 (Zp E q d x y (i + 1) - Zp E q d x y i) (p - Zp E q d x y i)) :
    ∃ i < k, p ∈ (fanTri E hq hd0 hd1 hz i).carrier := by
  have hgk : gF E q d x y k p ≤ 0 := by
    rw [gF_k E hkd]
    have : 0 ≤ q ^ k * gF E q d x y 0 p := mul_nonneg (by positivity) h0
    linarith
  by_contra hcon
  push Not at hcon
  have hstep : ∀ i < k, 0 ≤ gF E q d x y i p → 0 < gF E q d x y (i + 1) p := by
    intro i hi hgi
    by_contra hle
    push Not at hle
    exact hcon i hi ((mem_fanTri E hq hd0 hd1 hz i p).mpr ⟨hin i hi, hle, hgi⟩)
  have hall : ∀ m ≤ k, 0 ≤ gF E q d x y m p := by
    intro m
    induction m with
    | zero => intro _; exact h0
    | succ m ih =>
      intro hm
      exact (hstep m (by omega) (ih (by omega))).le
  have hk' : 0 < gF E q d x y k p := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simp at hkd
      exact absurd hkd.symm (Real.pi_pos.ne')
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      exact hstep m (by omega) (hall m (by omega))
  linarith

theorem sin_mul_nonneg {d : ℝ} {k : ℕ} (hd0 : 0 < d) (hkd : (k : ℝ) * d = Real.pi) {m : ℕ} (hm : m ≤ k) :
    0 ≤ Real.sin ((m : ℝ) * d) := by
  apply Real.sin_nonneg_of_nonneg_of_le_pi
  · positivity
  · rw [← hkd]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hd0.le

theorem gF_eq (E : Plane) (q d x y : ℝ) (i : ℕ) (p : Plane) :
    gF E q d x y i p = cross2 (mkPt (zX q d x y i) (zY q d x y i)) (p - E) := by
  unfold gF cross2
  simp only [PiLp.sub_apply, mkPt_zero, mkPt_one]

theorem convex_gF (E : Plane) (q d x y : ℝ) (i : ℕ) : Convex ℝ {p : Plane | 0 ≤ gF E q d x y i p} := by
  have := halfplane_convex (mkPt (zX q d x y i) (zY q d x y i)) E
  have h2 : {p : Plane | 0 ≤ gF E q d x y i p} = {z : Plane | 0 ≤ cross2 (mkPt (zX q d x y i) (zY q d x y i)) (z - E)} := by
    ext p; simp only [Set.mem_setOf_eq, gF_eq]
  rw [h2]; exact this

theorem gF_Zp (E : Plane) (q d x y : ℝ) (m j : ℕ) :
    gF E q d x y m (Zp E q d x y j) = q ^ (m + j) * Real.sin (j * d - m * d) * (x ^ 2 + y ^ 2) := by
  rw [← zXY_cross]
  unfold gF Zp
  simp only [mkPt_zero, mkPt_one]
  ring

theorem gF_E (E : Plane) (q d x y : ℝ) (m : ℕ) : gF E q d x y m E = 0 := by
  unfold gF; ring

theorem sin_diff_nonneg {d : ℝ} {k : ℕ} (hd0 : 0 < d) (hkd : (k : ℝ) * d = Real.pi) {m j : ℕ} (hm : m ≤ j) (hj : j ≤ k) :
    0 ≤ Real.sin ((j : ℝ) * d - m * d) := by
  have e : (j : ℝ) * d - m * d = ((j - m : ℕ) : ℝ) * d := by rw [Nat.cast_sub hm]; ring
  rw [e]
  exact sin_mul_nonneg hd0 hkd (by omega)

/-- `T_j` lies on the side `g_m >= 0` for `m <= j < k`. -/
theorem fan_sub (E : Plane) {q d x y : ℝ} (hq : 0 < q) (hd0 : 0 < d) (hd1 : d < Real.pi) (hz : 0 < x ^ 2 + y ^ 2) {k : ℕ}
    (hkd : (k : ℝ) * d = Real.pi) {m j : ℕ} (hm : m ≤ j) (hj : j < k) {p : Plane} (hp : p ∈ (fanTri E hq hd0 hd1 hz j).carrier) :
    0 ≤ gF E q d x y m p := by
  have hsub : (fanTri E hq hd0 hd1 hz j).carrier ⊆ {p : Plane | 0 ≤ gF E q d x y m p} := by
    unfold Tri.carrier
    apply convexHull_min _ (convex_gF E q d x y m)
    rintro _ ⟨i, rfl⟩
    have hv : ∀ j' : ℕ, m ≤ j' → j' ≤ k → 0 ≤ gF E q d x y m (Zp E q d x y j') := by
      intro j' h1 h2
      rw [gF_Zp]
      have := sin_diff_nonneg hd0 hkd h1 h2
      positivity
    fin_cases i
    · exact hv j hm (by omega)
    · exact hv (j + 1) (by omega) (by omega)
    · show 0 ≤ gF E q d x y m E
      rw [gF_E]
  exact hsub hp

theorem fan_sub_pos (E : Plane) {q d x y : ℝ} (hq : 0 < q) (hd0 : 0 < d) (hd1 : d < Real.pi) (hz : 0 < x ^ 2 + y ^ 2) {k : ℕ}
    (hkd : (k : ℝ) * d = Real.pi) {i : ℕ} (hi : i < k) {p : Plane} (hp : p ∈ (fanTri E hq hd0 hd1 hz i).carrier) :
    0 ≤ gF E q d x y 0 p :=
  fan_sub E hq hd0 hd1 hz hkd (Nat.zero_le i) hi hp

theorem zvec_ne (q d x y : ℝ) (hq : 0 < q) (hz : 0 < x ^ 2 + y ^ 2) (i : ℕ) : mkPt (zX q d x y i) (zY q d x y i) ≠ 0 := by
  intro h
  have h0 := congrArg (fun p : Plane => p 0) h
  have h1 := congrArg (fun p : Plane => p 1) h
  simp only [mkPt_zero, mkPt_one, PiLp.zero_apply] at h0 h1
  have hn : zX q d x y i ^ 2 + zY q d x y i ^ 2 = q ^ (2 * i) * (x ^ 2 + y ^ 2) := by
    unfold zX zY
    have := Real.sin_sq_add_cos_sq ((i : ℝ) * d)
    rw [pow_mul']
    nlinarith [this]
  rw [h0, h1] at hn
  have : 0 < q ^ (2 * i) * (x ^ 2 + y ^ 2) := by positivity
  nlinarith

/-- distinct fan triangles have disjoint interiors. -/
theorem fan_sep (E : Plane) {q d x y : ℝ} (hq : 0 < q) (hd0 : 0 < d) (hd1 : d < Real.pi) (hz : 0 < x ^ 2 + y ^ 2) {k : ℕ}
    (hkd : (k : ℝ) * d = Real.pi) {i j : ℕ} (hij : i < j) (hj : j < k) :
    Disjoint (interior (fanTri E hq hd0 hd1 hz i).carrier) (interior (fanTri E hq hd0 hd1 hz j).carrier) := by
  refine cross_sep E (mkPt (zX q d x y (i + 1)) (zY q d x y (i + 1))) (zvec_ne q d x y hq hz (i + 1)) 0 ?_ ?_
  · intro p hp
    have := ((mem_fanTri E hq hd0 hd1 hz i p).mp hp).2.1
    rw [gF_eq] at this
    exact this
  · intro p hp
    have := fan_sub E hq hd0 hd1 hz hkd (m := i + 1) (j := j) (by omega) hj hp
    rw [gF_eq] at this
    exact this

end Erdos634.Draft.Wk58

#print axioms Erdos634.Draft.Wk58.sector
