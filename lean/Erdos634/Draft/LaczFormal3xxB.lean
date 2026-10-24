import Mathlib
import Erdos634.Draft.LaczFormal3xxA
import Erdos634.Draft.LaczFormal3xxB1

/-!
# DCG 48 (2012), Theorem 3.6 and Corollary 3.7 as full IFF statements (the "if" directions are constructive)

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (DCG 48 (2012), Theorem 3.6, Corollary 3.7), Beeson-Zhang.

Printed: "a rectangle A can be tiled with congruent triangles of angles alpha, beta, gamma iff a permutation of (alpha, beta, gamma) satisfies:
gamma = pi/2 and sin alpha / sin beta is a rational multiple of the ratio of the sides of A."  Cor 3.7: same for the square, "sin alpha/sin beta is rational".

`thm36_if`: if `alpha, beta > 0`, `alpha + beta = pi/2` and `sin alpha/sin beta` is a rational multiple of `|w|/|u|` (or of its inverse), then `pgramSet O u w`
(`u ⟂ w`) has a `CongruentRegionDissection` whose model has angles `alpha, beta, pi/2` at distinct vertices.  Construction: `m x n` grid of copies of the
cell `rectC a b` (`L3xxB0.grid`, `2mn` tiles), moved onto the parallelogram by the isometry `L3xxB1.isoAff`.
`thm36_iff`, `cor37_iff`: the full equivalences, with the "tiled by congruent triangles of angles alpha, beta, gamma" side stated as
`exists N C, C.region = pgramSet O u w and exists sigma : Perm (Fin 3), forall t, angleAt C.model (sigma t) = ![alpha,beta,gamma] t`
(tiles congruent to the model via isometries incl. reflections, any `N`).  "A permutation of (alpha,beta,gamma)" is `exists i k j` pairwise distinct
with `A j = pi/2` and `LegRat (sin A_i / sin A_k) (|w|/|u|)` (`LegRat` = rational multiple of the ratio or of its inverse; the ratio of the sides of A is
unordered, and swapping i,k inverts the ratio).

Differences from the print: the print leaves "the ratio of the sides of A" unordered and the rectangle arbitrary; we take an arbitrary `pgramSet O u w`, `u ⟂ w`, and
hypotheses alpha, beta, gamma > 0 with sum pi (a triangle).  No other difference.
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.TilePlacement Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21
  Erdos634.Laczkovich.L2B7A Erdos634.Laczkovich.L3xxB0 Erdos634.Laczkovich.L3xxB1 Erdos634.Laczkovich.L2B6M Erdos634.Laczkovich.L1990N

namespace Erdos634.Laczkovich.L3xxB

/-- a rectangle `W x H` is dissected by an `m x n` grid with the cell angles `x, pi/2, pi/2 - x`, provided `H m cos x = W n sin x`. -/
theorem rect_cells (W H x : ℝ) (hW : 0 < W) (hH : 0 < H) (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hx0 : 0 < x) (hx1 : x < Real.pi / 2) (hrel : H * m * Real.cos x = W * n * Real.sin x) :
    ∃ (N : ℕ) (C : CongruentRegionDissection N), C.region = Rect W H ∧ angleAt C.model 0 = x ∧
      angleAt C.model 1 = Real.pi / 2 ∧ angleAt C.model 2 = Real.pi / 2 - x := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨l, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by omega⟩
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hl : (0 : ℝ) < (l : ℝ) + 1 := by positivity
  have ha : 0 < W / ((k : ℝ) + 1) := by positivity
  have hb : 0 < H / ((l : ℝ) + 1) := by positivity
  obtain ⟨N, C, hr, hmod⟩ := grid (W / ((k : ℝ) + 1)) (H / ((l : ℝ) + 1)) ha hb k l
  refine ⟨N, C, ?_, ?_⟩
  · rw [hr]; congr 1 <;> field_simp
  · rw [hmod]
    push_cast at hrel
    exact cell_angles _ _ x ha hb hx0 hx1 (by field_simp; linarith)

theorem thm36_if {O u w : Plane} (hu : u ≠ 0) (hw : w ≠ 0) (hperp : u 0 * w 0 + u 1 * w 1 = 0)
    (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (hsum : α + β = Real.pi / 2)
    (hL : LegRat (Real.sin α / Real.sin β) (‖w‖ / ‖u‖)) :
    ∃ (N : ℕ) (C : CongruentRegionDissection N), C.region = pgramSet O u w ∧
      ∃ i k j : Fin 3, i ≠ k ∧ i ≠ j ∧ k ≠ j ∧ angleAt C.model i = α ∧ angleAt C.model k = β ∧
        angleAt C.model j = Real.pi / 2 := by
  have hW : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hH : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have sα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  have sβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ (by linarith [Real.pi_pos])
  have cα : Real.cos α = Real.sin β := by rw [show β = Real.pi / 2 - α by linarith, Real.sin_pi_div_two_sub]
  have cβ : Real.cos β = Real.sin α := by rw [show α = Real.pi / 2 - β by linarith, Real.sin_pi_div_two_sub]
  obtain ⟨q, hq⟩ := hL
  have hρ : 0 < ‖w‖ / ‖u‖ := by positivity
  have hrpos : 0 < Real.sin α / Real.sin β := by positivity
  have hqpos : (0 : ℝ) < q := by
    rcases hq with h | h
    · by_contra hc; push_neg at hc
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hc hρ.le]
    · by_contra hc; push_neg at hc
      have : (0:ℝ) < (‖w‖ / ‖u‖)⁻¹ := by positivity
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hc this.le]
  have hqpos' : 0 < q := by exact_mod_cast hqpos
  have hnum : 0 < q.num := Rat.num_pos.mpr hqpos'
  have hden : 0 < q.den := q.den_pos
  have hqd : (q : ℝ) * q.den = (q.num.toNat : ℝ) := by
    have h1 : (q : ℝ) = q.num / q.den := Rat.cast_def q
    have h2 : ((q.num.toNat : ℤ) : ℝ) = (q.num : ℝ) := by rw [Int.toNat_of_nonneg hnum.le]
    have h3 : ((q.num.toNat : ℤ) : ℝ) = (q.num.toNat : ℝ) := by norm_cast
    rw [h1, ← h3, h2]; field_simp
  have hnn : 0 < q.num.toNat := by omega
  have hdd : (0 : ℝ) < q.den := by exact_mod_cast hden
  have hsr : Real.sin α = (Real.sin α / Real.sin β) * Real.sin β := by field_simp
  have hsr' : Real.sin β = (Real.sin β / Real.sin α) * Real.sin α := by field_simp
  have hβ2 : β < Real.pi / 2 := by linarith
  have hα2 : α < Real.pi / 2 := by linarith
  -- the cell dissection of `Rect |u| |w|`
  have key : ∃ (N : ℕ) (C : CongruentRegionDissection N), C.region = Rect ‖u‖ ‖w‖ ∧
      ∃ i k j : Fin 3, i ≠ k ∧ i ≠ j ∧ k ≠ j ∧ angleAt C.model i = α ∧ angleAt C.model k = β ∧
        angleAt C.model j = Real.pi / 2 := by
    rcases hq with h | h
    · obtain ⟨N, C, hr, h0, h1, h2⟩ := rect_cells ‖u‖ ‖w‖ α hW hH q.num.toNat q.den hnn hden hα hα2 (by
        have e : Real.sin α * ‖u‖ = q * ‖w‖ * Real.sin β := by
          rw [show Real.sin α = (Real.sin α / Real.sin β) * Real.sin β from hsr, h]; field_simp
        rw [cα, ← hqd]
        nlinarith [e])
      refine ⟨N, C, hr, 0, 2, 1, by decide, by decide, by decide, h0, ?_, h1⟩
      rw [h2]; linarith
    · obtain ⟨N, C, hr, h0, h1, h2⟩ := rect_cells ‖u‖ ‖w‖ β hW hH q.den q.num.toNat hden hnn hβ hβ2 (by
        have e : Real.sin α * ‖w‖ = q * ‖u‖ * Real.sin β := by
          rw [show Real.sin α = (Real.sin α / Real.sin β) * Real.sin β from hsr, h]; field_simp
        rw [cβ, ← hqd]
        nlinarith [e])
      refine ⟨N, C, hr, 2, 0, 1, by decide, by decide, by decide, ?_, h0, h1⟩
      rw [h2]; linarith
  obtain ⟨N, C, hr, hijk⟩ := key
  refine ⟨N, mapCongruentRegionDissection (isoAff O u w hu hw hperp) C, ?_, hijk⟩
  show (isoAff O u w hu hw hperp).toAffineEquiv '' C.region = _
  rw [hr]
  exact isoAff_image O u w hu hw hperp

theorem fin3_perm (i k j i0 k0 j0 : Fin 3) (h1 : i ≠ k) (h2 : i ≠ j) (h3 : k ≠ j) (g1 : i0 ≠ k0) (g2 : i0 ≠ j0) (g3 : k0 ≠ j0) :
    ∃ σ : Equiv.Perm (Fin 3), σ i = i0 ∧ σ k = k0 ∧ σ j = j0 := by
  revert i k j i0 k0 j0
  decide

theorem fin3_cover (i k j t : Fin 3) (h1 : i ≠ k) (h2 : i ≠ j) (h3 : k ≠ j) : t = i ∨ t = k ∨ t = j := by
  revert i k j t; decide

theorem fin3_other (j : Fin 3) : ∃ i k : Fin 3, i ≠ k ∧ i ≠ j ∧ k ≠ j := by
  fin_cases j
  · exact ⟨1, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide⟩

/-- the condition on `(alpha, beta, gamma)`: some ordering has `gamma = pi/2` and `sin alpha/sin beta` a rational multiple of the side ratio. -/
def Cond (A : Fin 3 → ℝ) (ρ : ℝ) : Prop :=
  ∃ i k j : Fin 3, i ≠ k ∧ i ≠ j ∧ k ≠ j ∧ A j = Real.pi / 2 ∧ LegRat (Real.sin (A i) / Real.sin (A k)) ρ

/-- **DCG48 Theorem 3.6 (full iff), as printed.** -/
theorem thm36_iff {O u w : Plane} (hu : u ≠ 0) (hw : w ≠ 0) (hperp : u 0 * w 0 + u 1 * w 1 = 0)
    (α β γ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi) :
    (∃ (N : ℕ) (C : CongruentRegionDissection N), C.region = pgramSet O u w ∧
        ∃ σ : Equiv.Perm (Fin 3), ∀ t, angleAt C.model (σ t) = ![α, β, γ] t) ↔
      Cond ![α, β, γ] (‖w‖ / ‖u‖) := by
  constructor
  · rintro ⟨N, C, hreg, σ, hσ⟩
    obtain ⟨j, hj, h⟩ := Erdos634.Laczkovich.L3xxA.thm36_only_if C O u w hu hw hperp hreg
    obtain ⟨i', k', h1, h2, h3⟩ := fin3_other (σ.symm j)
    refine ⟨i', k', σ.symm j, h1, h2, h3, ?_, ?_⟩
    · rw [← hσ, Equiv.apply_symm_apply]; exact hj
    · have := h (σ i') (σ k') (by intro e; exact h2 (σ.injective (by rw [e, Equiv.apply_symm_apply])))
        (by intro e; exact h3 (σ.injective (by rw [e, Equiv.apply_symm_apply]))) (fun e => h1 (σ.injective e))
      rwa [hσ, hσ] at this
  · rintro ⟨i, k, j, h1, h2, h3, hj, hL⟩
    have hpos : ∀ t, 0 < (![α, β, γ] : Fin 3 → ℝ) t := by intro t; fin_cases t <;> simpa
    have hs3 : (![α, β, γ] : Fin 3 → ℝ) i + (![α, β, γ] : Fin 3 → ℝ) k + (![α, β, γ] : Fin 3 → ℝ) j = Real.pi := by
      fin_cases i <;> fin_cases k <;> fin_cases j <;> simp at h1 h2 h3 ⊢ <;> linarith
    obtain ⟨N, C, hreg, i0, k0, j0, g1, g2, g3, a1, a2, a3⟩ :=
      thm36_if (O := O) hu hw hperp _ _ (hpos i) (hpos k) (by linarith) hL
    obtain ⟨σ, s1, s2, s3⟩ := fin3_perm i k j i0 k0 j0 h1 h2 h3 g1 g2 g3
    refine ⟨N, C, hreg, σ, fun t => ?_⟩
    rcases fin3_cover i k j t h1 h2 h3 with rfl | rfl | rfl
    · rw [s1]; exact a1
    · rw [s2]; exact a2
    · rw [s3, a3, hj]

/-- **DCG48 Corollary 3.7 (full iff), as printed**: the square (`|u| = |w|`). -/
theorem cor37_iff {O u w : Plane} (hu : u ≠ 0) (hw : w ≠ 0) (hperp : u 0 * w 0 + u 1 * w 1 = 0)
    (hsq : ‖u‖ = ‖w‖) (α β γ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi) :
    (∃ (N : ℕ) (C : CongruentRegionDissection N), C.region = pgramSet O u w ∧
        ∃ σ : Equiv.Perm (Fin 3), ∀ t, angleAt C.model (σ t) = ![α, β, γ] t) ↔
      ∃ i k j : Fin 3, i ≠ k ∧ i ≠ j ∧ k ≠ j ∧ (![α, β, γ] : Fin 3 → ℝ) j = Real.pi / 2 ∧
        ∃ q : ℚ, Real.sin ((![α, β, γ] : Fin 3 → ℝ) i) / Real.sin ((![α, β, γ] : Fin 3 → ℝ) k) = q := by
  rw [thm36_iff (O := O) hu hw hperp α β γ hα hβ hγ hsum]
  have hn : ‖w‖ / ‖u‖ = 1 := by rw [hsq]; exact div_self (norm_ne_zero_iff.mpr hw)
  unfold Cond LegRat
  rw [hn]
  constructor
  · rintro ⟨i, k, j, h1, h2, h3, hj, q, hq | hq⟩
    · exact ⟨i, k, j, h1, h2, h3, hj, q, by simpa using hq⟩
    · exact ⟨i, k, j, h1, h2, h3, hj, q, by simpa using hq⟩
  · rintro ⟨i, k, j, h1, h2, h3, hj, q, hq⟩
    exact ⟨i, k, j, h1, h2, h3, hj, q, Or.inl (by simpa using hq)⟩

/-! ### Non-vacuity: the iff is exercised on the square with the right isosceles triangle -/

theorem witness_cor37_iff :
    ∃ (O u w : Plane) (_ : u ≠ 0) (_ : w ≠ 0) (_ : u 0 * w 0 + u 1 * w 1 = 0) (_ : ‖u‖ = ‖w‖),
      ∃ (N : ℕ) (C : CongruentRegionDissection N), C.region = pgramSet O u w ∧
        ∃ σ : Equiv.Perm (Fin 3), ∀ t, angleAt C.model (σ t) = ![Real.pi / 4, Real.pi / 4, Real.pi / 2] t := by
  have hu : mkPt 1 0 ≠ 0 := by
    intro h; have := congrArg (fun x : Plane => x 0) h; simp [mkPt] at this
  have hw : mkPt 0 1 ≠ 0 := by
    intro h; have := congrArg (fun x : Plane => x 1) h; simp [mkPt] at this
  have hperp : (mkPt 1 0) 0 * (mkPt 0 1) 0 + (mkPt 1 0) 1 * (mkPt 0 1) 1 = 0 := by simp [mkPt]
  have hn : ‖mkPt 1 0‖ = ‖mkPt 0 1‖ := by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, mkPt]
  refine ⟨0, mkPt 1 0, mkPt 0 1, hu, hw, hperp, hn, ?_⟩
  exact (thm36_iff (O := 0) hu hw hperp (Real.pi / 4) (Real.pi / 4) (Real.pi / 2) (by positivity) (by positivity)
    (by positivity) (by ring)).mpr ⟨0, 1, 2, by decide, by decide, by decide, by simp, 1, Or.inl (by
      simp [hn]; rw [div_self (by positivity)] )⟩

end Erdos634.Laczkovich.L3xxB

#print axioms Erdos634.Laczkovich.L3xxB.thm36_if
#print axioms Erdos634.Laczkovich.L3xxB.thm36_iff
#print axioms Erdos634.Laczkovich.L3xxB.cor37_iff
#print axioms Erdos634.Laczkovich.L3xxB.witness_cor37_iff
