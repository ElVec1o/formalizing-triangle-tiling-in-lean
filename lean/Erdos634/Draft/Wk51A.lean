import Erdos634.Draft.Wk39Ins
import Erdos634.Draft.LaczFormalIIcWN13

/-!
# Wk51A: step sums of the winding number in the plane (DCG 19 Lemma 7, atoms R4b/R4c: the additive toolbox)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7;
winding layer of the corpus (`Wk39Path`, `Wk39Ins`, Beeson-Zhang style).
* `SP z a b`: the principal angle subtended at `z` by the step `a -> b` (the plane version of `Wk39.stepA`); `2 pi windP f z = sum_i SP z (f i) (f (i+1))` (`windP_eq_SP`).
* `SP_antisymm`, `SP_split` (collinear insertion), `SP_self`.
* `SP_tri_line`: three points of a line, `z` off the three segments between them: `SP a b + SP b c + SP c a = 0` (any order of the three on the line).
* Negative control `SP_tri_fails`: with `z` on the line (between the points) the identity fails.
-/

namespace Erdos634.Draft.Wk51

open scoped Classical
open Erdos634.Draft.LaczFormal.WN (toC windP edgeSetP mem_segment_toC mem_edgeSetP_iff)

open Erdos634.Geometry (Plane)

/-- the angle subtended at `z` by the step `a -> b` -/
noncomputable def SP (z a b : Plane) : ℝ := Erdos634.Draft.Wk39.stepA (toC z) (toC a) (toC b)

theorem SP_antisymm {z a b : Plane} (h : z ∉ segment ℝ a b) : SP z a b + SP z b a = 0 :=
  Erdos634.Draft.Wk39.stepA_antisymm (fun h' => h ((mem_segment_toC a b z).mpr h'))

theorem SP_split {z a u b : Plane} (hu : u ∈ segment ℝ a b) (hz : z ∉ segment ℝ a b) :
    SP z a u + SP z u b = SP z a b := by
  refine Erdos634.Draft.Wk39.stepA_split ?_ (fun h' => hz ((mem_segment_toC a b z).mpr h'))
  have := (mem_segment_toC a b u).mp hu
  exact this

theorem SP_self {z a : Plane} (h : z ∉ segment ℝ a a) : SP z a a = 0 := by
  have h1 : toC a - toC z ≠ 0 := by
    intro h0
    apply h
    rw [segment_same]
    have : toC z = toC a := (sub_eq_zero.mp h0).symm
    exact (toC.injective this)
  unfold SP Erdos634.Draft.Wk39.stepA
  rw [div_self h1]; simp

theorem windP_eq_SP {n : ℕ} [NeZero n] (f : Fin n → Plane) (z : Plane) :
    2 * Real.pi * windP f z = ∑ i : Fin n, SP z (f i) (f (i + 1)) := by
  unfold windP Erdos634.Draft.LaczFormal.WN.wind Erdos634.Draft.LaczFormal.WN.turnSum
  rw [mul_div_cancel₀ _ (by positivity)]
  rfl

/-- three points of a line, parameters `r, s, t` -/
theorem line_mem (a d : Plane) {r s t : ℝ} (h : (r ≤ s ∧ s ≤ t) ∨ (t ≤ s ∧ s ≤ r)) :
    a + s • d ∈ segment ℝ (a + r • d) (a + t • d) := by
  have key : ∀ {r s t : ℝ}, r ≤ s → s ≤ t → a + s • d ∈ segment ℝ (a + r • d) (a + t • d) := by
    intro r s t h1 h2
    by_cases hrt : r = t
    · have : s = r := by linarith
      rw [this]; exact left_mem_segment ℝ _ _
    · have hpos : 0 < t - r := by
        have : r < t := lt_of_le_of_ne (le_trans h1 h2) hrt
        linarith
      rw [segment_eq_image_lineMap]
      refine ⟨(s - r) / (t - r), ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).mpr (by linarith)⟩, ?_⟩
      rw [AffineMap.lineMap_apply]
      simp only [vsub_eq_sub, vadd_eq_add]
      have hne : t - r ≠ 0 := hpos.ne'
      match_scalars <;> field_simp <;> ring
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact key h1 h2
  · rw [segment_symm]; exact key h1 h2

theorem SP_tri {z a b c : Plane} (hb : b ∈ segment ℝ a c ∨ a ∈ segment ℝ c b ∨ c ∈ segment ℝ b a)
    (h1 : z ∉ segment ℝ a b) (h2 : z ∉ segment ℝ b c) (h3 : z ∉ segment ℝ c a) :
    SP z a b + SP z b c + SP z c a = 0 := by
  rcases hb with h | h | h
  · have h3' : z ∉ segment ℝ a c := by rwa [segment_symm]
    have := SP_split h h3'
    have := SP_antisymm h3'
    linarith
  · have h2' : z ∉ segment ℝ c b := by rwa [segment_symm]
    have e1 := SP_split h h2'
    have e2 := SP_antisymm h2'
    linarith
  · have h1' : z ∉ segment ℝ b a := by rwa [segment_symm]
    have e1 := SP_split h h1'
    have e2 := SP_antisymm h1'
    linarith

theorem SP_tri_line {z : Plane} (a d : Plane) (r s t : ℝ)
    (h1 : z ∉ segment ℝ (a + r • d) (a + s • d)) (h2 : z ∉ segment ℝ (a + s • d) (a + t • d))
    (h3 : z ∉ segment ℝ (a + t • d) (a + r • d)) :
    SP z (a + r • d) (a + s • d) + SP z (a + s • d) (a + t • d) + SP z (a + t • d) (a + r • d) = 0 := by
  refine SP_tri ?_ h1 h2 h3
  have key : (r ≤ s ∧ s ≤ t) ∨ (t ≤ s ∧ s ≤ r) ∨ (t ≤ r ∧ r ≤ s) ∨ (s ≤ r ∧ r ≤ t) ∨ (s ≤ t ∧ t ≤ r) ∨ (r ≤ t ∧ t ≤ s) := by
    rcases le_total r s with h1 | h1 <;> rcases le_total s t with h2 | h2 <;> rcases le_total r t with h3 | h3 <;> tauto
  rcases key with k | k | k | k | k | k
  · exact Or.inl (line_mem a d (Or.inl k))
  · exact Or.inl (line_mem a d (Or.inr k))
  · exact Or.inr (Or.inl (line_mem a d (Or.inl k)))
  · exact Or.inr (Or.inl (line_mem a d (Or.inr k)))
  · exact Or.inr (Or.inr (line_mem a d (Or.inl k)))
  · exact Or.inr (Or.inr (line_mem a d (Or.inr k)))

/-- the sum of the steps along a chain of points of a segment telescopes -/
theorem SP_chain {z : Plane} (a d : Plane) (c : ℕ → ℝ) (hc : Monotone c) (n : ℕ)
    (hz : z ∉ segment ℝ (a + c 0 • d) (a + c n • d)) :
    ∑ j ∈ Finset.range n, SP z (a + c j • d) (a + c (j + 1) • d) = SP z (a + c 0 • d) (a + c n • d) := by
  induction n with
  | zero => simpa using (SP_self (by simpa using hz)).symm
  | succ n ih =>
    have hu : a + c n • d ∈ segment ℝ (a + c 0 • d) (a + c (n + 1) • d) :=
      line_mem a d (Or.inl ⟨hc (Nat.zero_le n), hc (Nat.le_succ n)⟩)
    have hsub : segment ℝ (a + c 0 • d) (a + c n • d) ⊆ segment ℝ (a + c 0 • d) (a + c (n + 1) • d) :=
      (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hu
    rw [Finset.sum_range_succ, ih (fun h => hz (hsub h))]
    exact SP_split hu hz

/-- Negative control: `z = 0` on the segment `[(-1,0), (1,0)]`: antisymmetry of `SP` fails (the hypothesis `z` off the segment is needed). -/
theorem SP_antisymm_fails :
    SP 0 (!₂[-1, 0] : Plane) !₂[1, 0] + SP 0 (!₂[1, 0] : Plane) !₂[-1, 0] ≠ 0 := by
  have e1 : toC (!₂[-1, 0] : Plane) = -1 := by
    simp [Erdos634.Draft.LaczFormal.WN.toC, Complex.orthonormalBasisOneI_repr_symm_apply]
  have e2 : toC (!₂[1, 0] : Plane) = 1 := by
    simp [Erdos634.Draft.LaczFormal.WN.toC, Complex.orthonormalBasisOneI_repr_symm_apply]
  have e0 : toC (0 : Plane) = 0 := map_zero _
  unfold SP
  rw [e0, e1, e2]
  exact Erdos634.Draft.Wk39.arg_cancel_fails_on_segment

end Erdos634.Draft.Wk51
