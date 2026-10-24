import Erdos634.Draft.BeesonL77B

/-!
# Beeson 1206.1974 v7, Lemma 7.2 (i): straddling of a wall endpoint by a collinear tile edge (`straddle_dichotomy`)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.2 (i) and Def. 6.1 (iv)), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

`straddle_dichotomy`: for a segment `[X, Y]` and an edge `[P1, P2]` on the same line, one of: the edges meet in at most one point; the edge lies in `[X, Y]`; `X` or `Y`
is in the OPEN interior of the edge.  This is exactly the `hNS` hypothesis of `interior_segment_walk` for a chain edge, or the strengthened (iv) (`PivStrong`) at an endpoint.
-/

open Erdos634.Geometry

namespace Erdos634.Draft.BeesonL77

/-- the coordinate of `z` along the direction `v` from `X` -/
noncomputable def sP (v X z : Plane) : ℝ := ((z 0 - X 0) * v 0 + (z 1 - X 1) * v 1) / (v 0 ^ 2 + v 1 ^ 2)

theorem vsq_pos {v : Plane} (hv : v ≠ 0) : 0 < v 0 ^ 2 + v 1 ^ 2 := by
  by_contra h
  apply hv
  have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  ext i; fin_cases i <;> simp [h0, h1]

theorem pt_eq {v X z : Plane} (hv : v ≠ 0) (h : cross v (z - X) = 0) : z = X + sP v X z • v := by
  have hd := vsq_pos hv
  unfold cross at h
  simp only [PiLp.sub_apply] at h
  have e0 : z 0 = X 0 + sP v X z * v 0 := by
    unfold sP; field_simp; linear_combination (-(v 1)) * h
  have e1 : z 1 = X 1 + sP v X z * v 1 := by
    unfold sP; field_simp; linear_combination (v 0) * h
  ext i; fin_cases i
  · simpa using e0
  · simpa using e1

theorem sP_comb (v X P1 P2 : Plane) (u : ℝ) : sP v X ((1 - u) • P1 + u • P2) = (1 - u) * sP v X P1 + u * sP v X P2 := by
  unfold sP
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem sP_line {v : Plane} (hv : v ≠ 0) (X : Plane) (t : ℝ) : sP v X (X + t • v) = t := by
  have hd := vsq_pos hv
  unfold sP
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp
  ring

theorem interval_tri (s1 s2 : ℝ) :
    max s1 s2 ≤ 0 ∨ 1 ≤ min s1 s2 ∨ (0 ≤ min s1 s2 ∧ max s1 s2 ≤ 1) ∨ (min s1 s2 < 0 ∧ 0 < max s1 s2) ∨
      (min s1 s2 < 1 ∧ 1 < max s1 s2) := by
  by_cases h1 : max s1 s2 ≤ 0
  · exact Or.inl h1
  by_cases h2 : 1 ≤ min s1 s2
  · exact Or.inr (Or.inl h2)
  rw [not_le] at h1 h2
  by_cases h3 : 0 ≤ min s1 s2
  · by_cases h4 : max s1 s2 ≤ 1
    · exact Or.inr (Or.inr (Or.inl ⟨h3, h4⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, not_le.mp h4⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨not_le.mp h3, h1⟩)))

end Erdos634.Draft.BeesonL77
