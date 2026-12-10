import Erdos634.Draft.Wk35RegStruct

/-!
# Wk35FanC: the carrier of a regular polygon in fan coordinates; every fan tile lies in it

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012), Theorem 2.1 (vii), p. 335).

`det_vertex_nonneg`: for `i < M`, `n ≤ M`, `det3(V_i, V_{i+1}, V_n) = |w|² · 4 sin(d/2) sin(m d/2) sin((m-1) d/2) ≥ 0`
(`m = n - i` modulo `M`), so every vertex lies on the left of every edge; the centre does too (`det = |w|² sin d`).
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.CertGeom Erdos634.Draft.LaczFormal.Thm21

namespace Erdos634.Draft.Wk35

/-- the half-angle identity `sin(2u-2h) + sin 2h - sin 2u = 4 sin h sin u sin(u-h)`. -/
theorem half_angle (u h : ℝ) :
    Real.sin (2 * u - 2 * h) + Real.sin (2 * h) - Real.sin (2 * u) = 4 * Real.sin h * Real.sin u * Real.sin (u - h) := by
  simp only [Real.sin_sub, Real.sin_two_mul, Real.cos_two_mul]
  have hh := Real.sin_sq_add_cos_sq h
  have hu := Real.sin_sq_add_cos_sq u
  linear_combination (4 * Real.sin u * Real.cos u) * hh - (4 * Real.sin h * Real.cos h) * hu

variable (M : ℕ) (o0 o1 w0 w1 : ℝ)

/-- sign of the bracket for `0 ≤ m ≤ M`. -/
theorem bracket_nonneg (hM : 3 ≤ M) (m : ℕ) (hm : m ≤ M) :
    0 ≤ Real.sin (((m : ℝ) - 1) * dd M) + Real.sin (dd M) - Real.sin (m * dd M) := by
  have hM0 : 0 < M := by omega
  have hd := dd_pos M hM0
  have hMd := dd_mul_M M hM0
  set h := dd M / 2 with hh
  have e1 : ((m : ℝ) - 1) * dd M = 2 * ((m : ℝ) * h) - 2 * h := by rw [hh]; ring
  have e2 : dd M = 2 * h := by rw [hh]; ring
  have e3 : (m : ℝ) * dd M = 2 * ((m : ℝ) * h) := by rw [hh]; ring
  rw [e1, e3, e2]
  rw [half_angle]
  have sh : 0 ≤ Real.sin h := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi (by rw [hh]; positivity)
    have := dd_le_pi M hM; rw [hh]; linarith
  rcases Nat.eq_zero_or_pos m with rfl | hmp
  · simp
  · have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hmp
    have hmM : (m : ℝ) ≤ M := by exact_mod_cast hm
    have hpi : (M : ℝ) * h = Real.pi := by rw [hh]; linarith
    have hhpos : 0 < h := by rw [hh]; positivity
    have su : 0 ≤ Real.sin ((m : ℝ) * h) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      calc (m : ℝ) * h ≤ M * h := by nlinarith
        _ = Real.pi := hpi
    have sv : 0 ≤ Real.sin ((m : ℝ) * h - h) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith)
      calc (m : ℝ) * h - h ≤ M * h := by nlinarith
        _ = Real.pi := hpi
    positivity

theorem det_vertex_eq (i n : ℕ) :
    det3 (FX M o0 w0 w1 i) (FY M o1 w0 w1 i) (FX M o0 w0 w1 (i + 1)) (FY M o1 w0 w1 (i + 1))
        (FX M o0 w0 w1 n) (FY M o1 w0 w1 n)
      = (w0 ^ 2 + w1 ^ 2) * (Real.sin (n * dd M - ((i + 1 : ℕ) : ℝ) * dd M) + Real.sin (((i + 1 : ℕ) : ℝ) * dd M - i * dd M)
          - Real.sin (n * dd M - i * dd M)) := by
  have h1 := cross_F M o0 o1 w0 w1 (i + 1) n
  have h2 := cross_F M o0 o1 w0 w1 i (i + 1)
  have h3 := cross_F M o0 o1 w0 w1 i n
  unfold det3
  linear_combination h1 + h2 - h3

theorem det_vertex_aux (hM : 3 ≤ M) (hw : 0 < w0 ^ 2 + w1 ^ 2) (i n : ℕ) (h1 : i ≤ n) (h2 : n ≤ i + M) :
    0 ≤ det3 (FX M o0 w0 w1 i) (FY M o1 w0 w1 i) (FX M o0 w0 w1 (i + 1)) (FY M o1 w0 w1 (i + 1))
      (FX M o0 w0 w1 n) (FY M o1 w0 w1 n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = i + m := ⟨n - i, by omega⟩
  rw [det_vertex_eq]
  apply mul_nonneg hw.le
  have a1 : ((i + m : ℕ) : ℝ) * dd M - ((i + 1 : ℕ) : ℝ) * dd M = ((m : ℝ) - 1) * dd M := by push_cast; ring
  have a2 : ((i + 1 : ℕ) : ℝ) * dd M - (i : ℝ) * dd M = dd M := by push_cast; ring
  have a3 : ((i + m : ℕ) : ℝ) * dd M - (i : ℝ) * dd M = (m : ℝ) * dd M := by push_cast; ring
  rw [a1, a2, a3]
  exact bracket_nonneg M hM m (by omega)

/-- every vertex `V_n` (`n ≤ M`) lies on the left of every edge `V_i V_{i+1}`, `i < M`. -/
theorem det_vertex_nonneg (hM : 3 ≤ M) (hw : 0 < w0 ^ 2 + w1 ^ 2) (i n : ℕ) (hi : i < M) (hn : n ≤ M) :
    0 ≤ det3 (FX M o0 w0 w1 i) (FY M o1 w0 w1 i) (FX M o0 w0 w1 (i + 1)) (FY M o1 w0 w1 (i + 1))
      (FX M o0 w0 w1 n) (FY M o1 w0 w1 n) := by
  rcases Nat.lt_or_ge n i with h | h
  · have := det_vertex_aux M o0 o1 w0 w1 hM hw i (n + M) (by omega) (by omega)
    rwa [FX_per M o0 w0 w1 (by omega), FY_per M o1 w0 w1 (by omega)] at this
  · exact det_vertex_aux M o0 o1 w0 w1 hM hw i n h (by omega)

theorem det_centre_pos (hM : 3 ≤ M) (hw : 0 < w0 ^ 2 + w1 ^ 2) (i : ℕ) :
    0 < det3 (FX M o0 w0 w1 i) (FY M o1 w0 w1 i) (FX M o0 w0 w1 (i + 1)) (FY M o1 w0 w1 (i + 1)) o0 o1 := by
  rw [det_tile]; exact mul_pos hw (sin_dd_pos M hM)

section poly
variable {M : ℕ} [NeZero M]
variable {o0 o1 w0 w1 : ℝ}

theorem v_succ (hM : 3 ≤ M) (P : ConvPoly M)
    (hv : ∀ k : Fin M, P.v k = mkPt (FX M o0 w0 w1 k.val) (FY M o1 w0 w1 k.val)) (i : Fin M) :
    P.v (i + 1) = mkPt (FX M o0 w0 w1 (i.val + 1)) (FY M o1 w0 w1 (i.val + 1)) := by
  rcases val_succ hM i with ⟨h, -⟩ | ⟨h, h'⟩
  · rw [hv (i + 1), h]
  · rw [hv (i + 1), h]
    have e1 := FX_per M o0 w0 w1 (by omega) 0
    have e2 := FY_per M o1 w0 w1 (by omega) 0
    rw [h']
    simp only [zero_add] at e1 e2
    rw [e1, e2]

/-- the carrier of `P` in fan coordinates. -/
theorem mem_carrier_iff (hM : 3 ≤ M) (P : ConvPoly M)
    (hv : ∀ k : Fin M, P.v k = mkPt (FX M o0 w0 w1 k.val) (FY M o1 w0 w1 k.val)) (x : Plane) :
    x ∈ P.carrier ↔ ∀ i : Fin M, 0 ≤ det3 (FX M o0 w0 w1 i.val) (FY M o1 w0 w1 i.val)
      (FX M o0 w0 w1 (i.val + 1)) (FY M o1 w0 w1 (i.val + 1)) (x 0) (x 1) := by
  unfold ConvPoly.carrier
  simp only [Set.mem_setOf_eq]
  refine forall_congr' fun i => ?_
  rw [v_succ hM P hv i, hv i]
  have : cross2 (mkPt (FX M o0 w0 w1 (i.val + 1)) (FY M o1 w0 w1 (i.val + 1)) - mkPt (FX M o0 w0 w1 i.val) (FY M o1 w0 w1 i.val))
      (x - mkPt (FX M o0 w0 w1 i.val) (FY M o1 w0 w1 i.val)) =
      det3 (FX M o0 w0 w1 i.val) (FY M o1 w0 w1 i.val) (FX M o0 w0 w1 (i.val + 1)) (FY M o1 w0 w1 (i.val + 1)) (x 0) (x 1) := by
    unfold cross2 det3
    simp only [PiLp.sub_apply, mkPt_zero, mkPt_one]
    ring
  rw [this]

theorem carrier_convex (P : ConvPoly M) : Convex ℝ P.carrier := by
  have : P.carrier = ⋂ i : Fin M, {x : Plane | 0 ≤ lineFun (P.v i 0) (P.v i 1) (P.v (i + 1) 0) (P.v (i + 1) 1) x} := by
    ext x
    simp only [ConvPoly.carrier, Set.mem_setOf_eq, Set.mem_iInter, lineFun_apply]
    refine forall_congr' fun i => ?_
    have : cross2 (P.v (i + 1) - P.v i) (x - P.v i) =
        (P.v (i + 1) 0 - P.v i 0) * (x 1 - P.v i 1) - (x 0 - P.v i 0) * (P.v (i + 1) 1 - P.v i 1) := by
      unfold cross2; simp only [PiLp.sub_apply]; ring
    rw [this]
  rw [this]
  refine convex_iInter fun i => ?_
  exact (convex_Ici (0 : ℝ)).affine_preimage (lineFun (P.v i 0) (P.v i 1) (P.v (i + 1) 0) (P.v (i + 1) 1))

/-- **every fan tile of a regular polygon in fan coordinates lies in the polygon.** -/
theorem fanTile_sub (hM : 3 ≤ M) (hw : 0 < w0 ^ 2 + w1 ^ 2) (P : ConvPoly M)
    (hv : ∀ k : Fin M, P.v k = mkPt (FX M o0 w0 w1 k.val) (FY M o1 w0 w1 k.val)) (k : ℕ) (hk : k < M) :
    (fanTile M o0 o1 w0 w1 hM hw k).carrier ⊆ P.carrier := by
  refine convexHull_min ?_ (carrier_convex P)
  rintro _ ⟨m, rfl⟩
  rw [mem_carrier_iff hM P hv]
  intro i
  fin_cases m <;>
    simp only [fanTile_pts, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, mkPt_zero, mkPt_one]
  · exact det_vertex_nonneg M o0 o1 w0 w1 hM hw i.val k i.isLt hk.le
  · exact det_vertex_nonneg M o0 o1 w0 w1 hM hw i.val (k + 1) i.isLt hk
  · exact (det_centre_pos M o0 o1 w0 w1 hM hw i.val).le

end poly

end Erdos634.Draft.Wk35
