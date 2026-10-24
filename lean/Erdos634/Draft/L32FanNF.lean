import Mathlib
import Erdos634.Draft.L32FanNE

/-!
# DCG 48 (2012) Remark 2.3, general N, part F: the similarity invariant, continuum many fans, the theorem

NOTE, UNAUDITED.  Credit: Laczkovich (DCG 48 (2012), Remark 2.3), Beeson-Zhang.  Formalization debt.
-/

namespace Erdos634.Draft.L32FanN

open Erdos634.Geometry Erdos634.CertCoord Erdos634.AreaDet Erdos634.RegionDissection Erdos634.TilePlacement
open Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal.RG Erdos634.Draft.L32Fan3

/-- Leg-to-chord: the chord length `c = sqrt(2 - 2 cos gamma)`. -/
noncomputable def cc (γ : ℝ) : ℝ := Real.sqrt (2 - 2 * Real.cos γ)

theorem unit_dist (θ : ℝ) : dist (PtR θ) (mkPt 0 0) = 1 := by
  have h := unit_sq θ
  rw [← Real.sqrt_sq (dist_nonneg (x := PtR θ) (y := mkPt 0 0)), h]; simp

theorem chord_dist (γ θ : ℝ) : dist (PtR θ) (PtR (θ + γ)) = cc γ := by
  rw [← Real.sqrt_sq (dist_nonneg (x := PtR θ) (y := PtR (θ + γ))), chord_sq]; rfl

/-- The side lengths `dist (v i) (v (i+1))` of the fan polygon. -/
noncomputable def sd (m : ℕ) (γ : ℝ) (i : Fin (m + 2)) : ℝ := dist (fanV m γ i) (fanV m γ (i + 1))

/-- shortest side over longest side -/
noncomputable def sideRatio (m : ℕ) (γ : ℝ) : ℝ :=
  (Finset.univ.inf' Finset.univ_nonempty (sd m γ)) / (Finset.univ.sup' Finset.univ_nonempty (sd m γ))

theorem sd_cases (m : ℕ) (γ : ℝ) (i : Fin (m + 2)) : sd m γ i = 1 ∨ sd m γ i = cc γ := by
  unfold sd fanV
  rw [val_succ]
  rcases hi : (i : ℕ) with _ | a
  · left
    rw [if_neg (by omega)]
    simp only [vtx]
    rw [dist_comm]
    simpa using unit_dist ((0 : ℕ) * γ)
  · by_cases h : a + 1 = m + 1
    · left
      rw [if_pos h]
      simp only [vtx]
      exact unit_dist _
    · right
      rw [if_neg h]
      simp only [vtx]
      rw [cast_succ_mul]
      exact chord_dist γ _

theorem sd_zero (m : ℕ) (γ : ℝ) : sd m γ ⟨0, by omega⟩ = 1 := by
  unfold sd fanV
  have : ((⟨0, by omega⟩ + 1 : Fin (m + 2)) : ℕ) = 1 := by
    rw [val_succ]; simp
  show dist (vtx γ 0) (vtx γ ((⟨0, by omega⟩ + 1 : Fin (m + 2)) : ℕ)) = 1
  rw [this]
  simp only [vtx]
  rw [dist_comm]
  simpa using unit_dist ((0 : ℕ) * γ)

theorem sd_one (m : ℕ) (hm : 1 ≤ m) (γ : ℝ) : sd m γ ⟨1, by omega⟩ = cc γ := by
  unfold sd fanV
  have : ((⟨1, by omega⟩ + 1 : Fin (m + 2)) : ℕ) = 2 := by
    rw [val_succ]; simp; omega
  show dist (vtx γ 1) (vtx γ ((⟨1, by omega⟩ + 1 : Fin (m + 2)) : ℕ)) = cc γ
  rw [this]
  simp only [vtx]
  have := chord_dist γ (((0 : ℕ) : ℝ) * γ)
  have e : ((1 : ℕ) : ℝ) * γ = ((0 : ℕ) : ℝ) * γ + γ := by simp
  rw [e]
  exact this

theorem cc_le_one {γ : ℝ} (h0 : 0 < γ) (h1 : γ ≤ Real.pi / 3) : cc γ ≤ 1 := by
  unfold cc
  apply Real.sqrt_le_one.mpr
  have : Real.cos (Real.pi / 3) ≤ Real.cos γ := Real.cos_le_cos_of_nonneg_of_le_pi h0.le (by linarith [Real.pi_pos]) h1
  rw [Real.cos_pi_div_three] at this
  linarith

theorem cc_nonneg (γ : ℝ) : 0 ≤ cc γ := Real.sqrt_nonneg _

theorem sideRatio_eq (m : ℕ) (hm : 1 ≤ m) {γ : ℝ} (h0 : 0 < γ) (h1 : γ ≤ Real.pi / 3) : sideRatio m γ = cc γ := by
  have hc := cc_le_one h0 h1
  have hmin : Finset.univ.inf' Finset.univ_nonempty (sd m γ) = cc γ := by
    apply le_antisymm
    · rw [← sd_one m hm γ]; exact Finset.inf'_le _ (Finset.mem_univ _)
    · apply Finset.le_inf'
      intro i _
      rcases sd_cases m γ i with h | h
      · rw [h]; exact hc
      · rw [h]
  have hmax : Finset.univ.sup' Finset.univ_nonempty (sd m γ) = 1 := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro i _
      rcases sd_cases m γ i with h | h
      · rw [h]
      · rw [h]; exact hc
    · rw [← sd_zero m γ]; exact Finset.le_sup' _ (Finset.mem_univ _)
  unfold sideRatio
  rw [hmin, hmax, div_one]

theorem cc_injOn {γ γ' : ℝ} (h0 : 0 < γ) (h1 : γ ≤ Real.pi / 3) (h0' : 0 < γ') (h1' : γ' ≤ Real.pi / 3)
    (h : cc γ = cc γ') : γ = γ' := by
  have hn : 0 ≤ 2 - 2 * Real.cos γ := by linarith [Real.cos_le_one γ]
  have hn' : 0 ≤ 2 - 2 * Real.cos γ' := by linarith [Real.cos_le_one γ']
  have := (Real.sqrt_inj hn hn').1 h
  have hcos : Real.cos γ = Real.cos γ' := by linarith
  exact Real.injOn_cos ⟨h0.le, by linarith [Real.pi_pos]⟩ ⟨h0'.le, by linarith [Real.pi_pos]⟩ hcos

theorem sideRatio_injective (m : ℕ) (hm : 1 ≤ m) :
    Function.Injective (fun γ : Set.Ioo (0 : ℝ) (Real.pi / (m + 3)) => sideRatio m γ.1) := by
  intro a b h
  have hb : ∀ g : Set.Ioo (0 : ℝ) (Real.pi / (m + 3)), g.1 ≤ Real.pi / 3 := by
    intro g
    have h2 : Real.pi / (m + 3) ≤ Real.pi / 3 := by
      apply div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
      have : (0 : ℝ) ≤ m := by positivity
      linarith
    exact g.2.2.le.trans h2
  have h' : sideRatio m a.1 = sideRatio m b.1 := h
  rw [sideRatio_eq m hm a.2.1 (hb a), sideRatio_eq m hm b.2.1 (hb b)] at h'
  exact Subtype.ext (cc_injOn a.2.1 (hb a) b.2.1 (hb b) h')

theorem fan_cond (m : ℕ) (hm : 1 ≤ m) {γ : ℝ} (h : γ ∈ Set.Ioo (0 : ℝ) (Real.pi / (m + 3))) :
    0 < γ ∧ (m : ℝ) * γ < Real.pi := by
  refine ⟨h.1, ?_⟩
  have h3 : (0 : ℝ) < m + 3 := by positivity
  have := h.2
  rw [lt_div_iff₀ h3] at this
  have hm0 : (0 : ℝ) ≤ m := by positivity
  nlinarith [Real.pi_pos]

open Cardinal in
/-- **DCG 48 (2012), Remark 2.3, for every `N = m + 2 >= 3`** (`m` = number of tiles, `N-2` in the print).  For every `0 < gamma <
pi/m` the apex-`gamma` unit isosceles fan `X, P_0, ..., P_m` is a strictly convex `N`-gon with a `PolyTiling m (m+2)` by its `m` rotated
copies, with an angle-preserving vertex correspondence for which the tiling is irregular (`IrregularIdx`); the polygon of the tiling has
vertices `fanV m gamma`.  The side-ratio similarity invariant is injective on `gamma in (0, pi/(m+3))`, so there are continuum many
pairwise non-similar such `N`-gons. -/
theorem remark23_general (m : ℕ) (hm : 1 ≤ m) :
    (∀ (γ : ℝ) (hg : 0 < γ) (hmg : (m : ℝ) * γ < Real.pi),
        ∃ (T : PolyTiling m (m + 2)) (idx : Fin m → Equiv.Perm (Fin 3)), T.P.v = fanV m γ ∧
          (∀ i v, angleAt T.C.model (idx i v) = angleAt (T.C.tile i) v) ∧ IrregularIdx T.C idx) ∧
    Function.Injective (fun γ : Set.Ioo (0 : ℝ) (Real.pi / (m + 3)) => sideRatio m γ.1) ∧
    Cardinal.mk (Set.range (fun γ : Set.Ioo (0 : ℝ) (Real.pi / (m + 3)) => sideRatio m γ.1)) = Cardinal.continuum := by
  refine ⟨fun γ hg hmg => ⟨fanPT m γ hm hg hmg, fun _ => 1, rfl, fan_idxA m γ hm hg hmg, fan_irr m γ hm hg hmg⟩,
    sideRatio_injective m hm, ?_⟩
  rw [Cardinal.mk_range_eq _ (sideRatio_injective m hm)]
  have : (0 : ℝ) < Real.pi / (m + 3) := by positivity
  exact Cardinal.mk_Ioo_real this

/-- The case `N >= 5` of the Remark (and every `N >= 3`): `N = m + 2`. -/
theorem remark23_N5 (N : ℕ) (hN : 5 ≤ N) :
    (∀ (γ : ℝ) (hg : 0 < γ) (hmg : ((N - 2 : ℕ) : ℝ) * γ < Real.pi),
        ∃ (T : PolyTiling (N - 2) (N - 2 + 2)) (idx : Fin (N - 2) → Equiv.Perm (Fin 3)), T.P.v = fanV (N - 2) γ ∧
          (∀ i v, angleAt T.C.model (idx i v) = angleAt (T.C.tile i) v) ∧ IrregularIdx T.C idx) ∧
    Cardinal.mk (Set.range (fun γ : Set.Ioo (0 : ℝ) (Real.pi / ((N - 2 : ℕ) + 3)) => sideRatio (N - 2) γ.1)) =
      Cardinal.continuum :=
  ⟨(remark23_general (N - 2) (by omega)).1, (remark23_general (N - 2) (by omega)).2.2⟩

end Erdos634.Draft.L32FanN

#print axioms Erdos634.Draft.L32FanN.remark23_general
#print axioms Erdos634.Draft.L32FanN.remark23_N5
