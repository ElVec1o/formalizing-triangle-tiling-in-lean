import Erdos634.Draft.Wk35FanA

/-!
# Wk35FanB: pairwise disjoint interiors of the fan tiles

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012), Theorem 2.1 (vii), p. 335).

For `i < j < M` the tiles `(V_i, V_{i+1}, o)`, `(V_j, V_{j+1}, o)` are separated by a line through the centre `o` and `V_{i+1}` (if `2(j-i) ≤ M`)
or `V_{j+1}` (otherwise).
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.CertGeom

namespace Erdos634.Draft.Wk35

variable (M : ℕ) (o0 o1 w0 w1 : ℝ)

theorem lineF_pt (m n : ℕ) :
    lineFun o0 o1 (FX M o0 w0 w1 m) (FY M o1 w0 w1 m) (mkPt (FX M o0 w0 w1 n) (FY M o1 w0 w1 n))
      = (w0 ^ 2 + w1 ^ 2) * Real.sin (n * dd M - m * dd M) := by
  rw [lineFun_apply, mkPt_zero, mkPt_one, ← cross_F M o0 o1 w0 w1 m n]; ring

theorem lineF_o (m : ℕ) : lineFun o0 o1 (FX M o0 w0 w1 m) (FY M o1 w0 w1 m) (mkPt o0 o1) = 0 := by
  rw [lineFun_apply, mkPt_zero, mkPt_one]; ring

theorem lineG_pt (m n : ℕ) :
    lineFun o0 o1 (2 * o0 - FX M o0 w0 w1 m) (2 * o1 - FY M o1 w0 w1 m) (mkPt (FX M o0 w0 w1 n) (FY M o1 w0 w1 n))
      = -((w0 ^ 2 + w1 ^ 2) * Real.sin (n * dd M - m * dd M)) := by
  rw [lineFun_apply, mkPt_zero, mkPt_one]
  have := cross_F M o0 o1 w0 w1 m n
  linear_combination (-1 : ℝ) * this

theorem lineG_o (m : ℕ) :
    lineFun o0 o1 (2 * o0 - FX M o0 w0 w1 m) (2 * o1 - FY M o1 w0 w1 m) (mkPt o0 o1) = 0 := by
  rw [lineFun_apply, mkPt_zero, mkPt_one]; ring

theorem disj_of_signs (hM : 3 ≤ M) (hw : 0 < w0 ^ 2 + w1 ^ 2) (i j m : ℕ)
    (a1 : Real.sin (i * dd M - m * dd M) ≤ 0) (a2 : Real.sin (((i + 1 : ℕ) : ℝ) * dd M - m * dd M) ≤ 0)
    (b1 : 0 ≤ Real.sin (j * dd M - m * dd M)) (b2 : 0 ≤ Real.sin (((j + 1 : ℕ) : ℝ) * dd M - m * dd M)) :
    Disjoint (interior (fanTile M o0 o1 w0 w1 hM hw i).carrier) (interior (fanTile M o0 o1 w0 w1 hM hw j).carrier) := by
  have hne : o0 ≠ FX M o0 w0 w1 m ∨ o1 ≠ FY M o1 w0 w1 m := by
    by_contra hcon
    push Not at hcon
    have := norm_F M o0 o1 w0 w1 m
    rw [← hcon.1, ← hcon.2] at this
    nlinarith
  have hne' : o0 ≠ 2 * o0 - FX M o0 w0 w1 m ∨ o1 ≠ 2 * o1 - FY M o1 w0 w1 m := by
    rcases hne with h | h
    · left; intro h'; apply h; linarith
    · right; intro h'; apply h; linarith
  have hpos := hw
  refine interiors_disjoint_of_separating (lineFun o0 o1 (FX M o0 w0 w1 m) (FY M o1 w0 w1 m))
    (lineFun_linear_ne_zero hne) 0 ?_ ?_
  · refine le_of_forall_pts_le _ ?_
    intro k
    rw [fanTile_pts]
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    · rw [lineF_pt]; exact mul_nonpos_of_nonneg_of_nonpos hw.le a1
    · rw [lineF_pt]; exact mul_nonpos_of_nonneg_of_nonpos hw.le a2
    · rw [lineF_o]
  · intro x hx
    have := le_of_forall_pts_le (t := fanTile M o0 o1 w0 w1 hM hw j)
      (lineFun o0 o1 (2 * o0 - FX M o0 w0 w1 m) (2 * o1 - FY M o1 w0 w1 m)) (c := 0) ?_ x hx
    · simp only [lineFun_apply] at this ⊢
      nlinarith [this]
    · intro k
      rw [fanTile_pts]
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
      · rw [lineG_pt]; have := mul_nonneg hw.le b1; linarith
      · rw [lineG_pt]; have := mul_nonneg hw.le b2; linarith
      · rw [lineG_o]

/-- **Distinct fan tiles have disjoint interiors** (`i < j < M`). -/
theorem fanTile_disj_lt (hM : 3 ≤ M) (hw : 0 < w0 ^ 2 + w1 ^ 2) (i j : ℕ) (hij : i < j) (hj : j < M) :
    Disjoint (interior (fanTile M o0 o1 w0 w1 hM hw i).carrier) (interior (fanTile M o0 o1 w0 w1 hM hw j).carrier) := by
  have hM0 : 0 < M := by omega
  have hd := dd_pos M hM0
  have hMd := dd_mul_M M hM0
  have hsin : 0 < Real.sin (dd M) := sin_dd_pos M hM
  obtain ⟨s, rfl⟩ : ∃ s, j = i + s + 1 := ⟨j - i - 1, by omega⟩
  by_cases hcase : 2 * (s + 1) ≤ M
  · -- separating line through `V_{i+1}`
    refine disj_of_signs M o0 o1 w0 w1 hM hw i (i + s + 1) (i + 1) ?_ ?_ ?_ ?_
    · have : (i : ℝ) * dd M - ((i + 1 : ℕ) : ℝ) * dd M = -dd M := by push_cast; ring
      rw [this, Real.sin_neg]; linarith
    · have : ((i + 1 : ℕ) : ℝ) * dd M - ((i + 1 : ℕ) : ℝ) * dd M = 0 := by ring
      rw [this, Real.sin_zero]
    · have : ((i + s + 1 : ℕ) : ℝ) * dd M - ((i + 1 : ℕ) : ℝ) * dd M = (s : ℝ) * dd M := by push_cast; ring
      rw [this]; exact sin_dd_nonneg M hM0 s (by omega)
    · have : ((i + s + 1 + 1 : ℕ) : ℝ) * dd M - ((i + 1 : ℕ) : ℝ) * dd M = ((s + 1 : ℕ) : ℝ) * dd M := by push_cast; ring
      rw [this]; exact sin_dd_nonneg M hM0 (s + 1) hcase
  · -- separating line through `V_{j+1}`, roles exchanged
    apply Disjoint.symm
    obtain ⟨a, ha⟩ : ∃ a, a + (s + 2) = M := ⟨M - (s + 2), by omega⟩
    obtain ⟨a', ha'⟩ : ∃ a', a' + (s + 1) = M := ⟨M - (s + 1), by omega⟩
    have haR : (a : ℝ) + s + 2 = M := by exact_mod_cast (by omega : a + s + 2 = M)
    have ha'R : (a' : ℝ) + s + 1 = M := by exact_mod_cast (by omega : a' + s + 1 = M)
    refine disj_of_signs M o0 o1 w0 w1 hM hw (i + s + 1) i (i + s + 1 + 1) ?_ ?_ ?_ ?_
    · have : ((i + s + 1 : ℕ) : ℝ) * dd M - ((i + s + 1 + 1 : ℕ) : ℝ) * dd M = -dd M := by push_cast; ring
      rw [this, Real.sin_neg]; linarith
    · have : ((i + s + 1 + 1 : ℕ) : ℝ) * dd M - ((i + s + 1 + 1 : ℕ) : ℝ) * dd M = 0 := by ring
      rw [this, Real.sin_zero]
    · have : (i : ℝ) * dd M - ((i + s + 1 + 1 : ℕ) : ℝ) * dd M = (a : ℝ) * dd M - 2 * Real.pi := by
        push_cast
        linear_combination (-(dd M)) * haR - hMd
      rw [this, Real.sin_sub_two_pi]; exact sin_dd_nonneg M hM0 a (by omega)
    · have : ((i + 1 : ℕ) : ℝ) * dd M - ((i + s + 1 + 1 : ℕ) : ℝ) * dd M = (a' : ℝ) * dd M - 2 * Real.pi := by
        push_cast
        linear_combination (-(dd M)) * ha'R - hMd
      rw [this, Real.sin_sub_two_pi]; exact sin_dd_nonneg M hM0 a' (by omega)

end Erdos634.Draft.Wk35
