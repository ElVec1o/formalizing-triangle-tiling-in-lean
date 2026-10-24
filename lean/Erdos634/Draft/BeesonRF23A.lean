import Mathlib
import Erdos634.Draft.FluxCore

/-!
# Maximal segments, step A: the line parametrisation and the one-dimensional maximal interval

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Defs. 9-10, Lemma 25; 1206.1974 v7, Def. 10.x), Beeson-Zhang (arXiv 2604.01314, Def. 2.1), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

`lp P Q s = P + s (Q - P)` parametrises the line `PQ`.  `maxInterval`: a closed set `W` of reals that is bounded above and below and contains `[0,1]` has a largest interval `[a,b] ⊆ W` around `[0,1]`.
`ends_on_line`: if `X ≠ Y` lie on the line and `[X,Y] ⊆ [X',Y']` then `X'`, `Y'` lie on the line.
-/

open Set

namespace Erdos634.Draft.BeesonRF23

open Erdos634.Geometry

/-- Point of the line `PQ` with parameter `s`. -/
noncomputable def lp (P Q : Plane) (s : ℝ) : Plane := P + s • (Q - P)

theorem lp_zero (P Q : Plane) : lp P Q 0 = P := by simp [lp]

theorem lp_one (P Q : Plane) : lp P Q 1 = Q := by simp [lp]

theorem lp_cont (P Q : Plane) : Continuous (lp P Q) := by
  unfold lp; fun_prop

theorem lp_eq_lineMap (P Q : Plane) : (⇑(AffineMap.lineMap P Q : ℝ →ᵃ[ℝ] Plane)) = lp P Q := by
  funext s
  simp [lp, AffineMap.lineMap_apply, add_comm]

theorem seg_lp (P Q : Plane) (a b : ℝ) : segment ℝ (lp P Q a) (lp P Q b) = lp P Q '' uIcc a b := by
  rw [← lp_eq_lineMap, ← image_segment, segment_eq_uIcc]

theorem lp_inj {P Q : Plane} (h : P ≠ Q) {s t : ℝ} (hst : lp P Q s = lp P Q t) : s = t := by
  have h1 : (s - t) • (Q - P) = 0 := by
    have : P + s • (Q - P) = P + t • (Q - P) := hst
    have h2 := add_left_cancel this
    rw [sub_smul, h2, sub_self]
  rcases smul_eq_zero.mp h1 with h3 | h3
  · linarith
  · exact absurd (sub_eq_zero.mp h3).symm h

theorem lp_sub (P Q : Plane) (s t : ℝ) : lp P Q s - lp P Q t = (s - t) • (Q - P) := by
  unfold lp; rw [sub_smul]; abel

/-- Right extension in one dimension. -/
theorem maxR (W : Set ℝ) (hc : IsClosed W) (hb : BddAbove W) (h01 : Icc (0 : ℝ) 1 ⊆ W) :
    ∃ b : ℝ, 1 ≤ b ∧ Icc 0 b ⊆ W ∧ ∀ b', Icc 0 b' ⊆ W → b' ≤ b := by
  set T : Set ℝ := {b' | 1 ≤ b' ∧ Icc 0 b' ⊆ W} with hT
  have hne : T.Nonempty := ⟨1, le_refl _, h01⟩
  have hbT : BddAbove T := by
    obtain ⟨B, hB⟩ := hb
    exact ⟨B, fun b' hb' => hB (hb'.2 ⟨by linarith [hb'.1], le_refl _⟩)⟩
  refine ⟨sSup T, le_csSup hbT ⟨le_refl _, h01⟩, ?_, ?_⟩
  · have h1 : 1 ≤ sSup T := le_csSup hbT ⟨le_refl _, h01⟩
    have hIco : Ico 0 (sSup T) ⊆ W := by
      intro r hr
      obtain ⟨b', hb', hrb⟩ := exists_lt_of_lt_csSup hne hr.2
      exact hb'.2 ⟨hr.1, hrb.le⟩
    have hcl : Icc 0 (sSup T) ⊆ W := by
      rw [← closure_Ico (by linarith : (0 : ℝ) ≠ sSup T)]
      exact closure_minimal hIco hc
    exact hcl
  · intro b' hb'
    by_cases h : b' < 1
    · have h1 : 1 ≤ sSup T := le_csSup hbT ⟨le_refl _, h01⟩
      linarith
    · exact le_csSup hbT ⟨not_lt.mp h, hb'⟩

/-- The largest interval of a closed bounded set around `[0,1]`. -/
theorem maxInterval (W : Set ℝ) (hc : IsClosed W) (hb : BddAbove W) (hb' : BddBelow W) (h01 : Icc (0 : ℝ) 1 ⊆ W) :
    ∃ a b : ℝ, a ≤ 0 ∧ 1 ≤ b ∧ Icc a b ⊆ W ∧ ∀ a' b' : ℝ, a' ≤ 0 → 1 ≤ b' → Icc a' b' ⊆ W → a ≤ a' ∧ b' ≤ b := by
  obtain ⟨b, hb1, hbW, hbm⟩ := maxR W hc hb h01
  have hneg : IsClosed ((fun s : ℝ => 1 - s) ⁻¹' W) := hc.preimage (by fun_prop)
  have hbd : BddAbove ((fun s : ℝ => 1 - s) ⁻¹' W) := by
    obtain ⟨B, hB⟩ := hb'
    exact ⟨1 - B, fun s hs => by have := hB hs; simp only [mem_preimage] at this; linarith [this]⟩
  have h01' : Icc (0 : ℝ) 1 ⊆ (fun s : ℝ => 1 - s) ⁻¹' W := by
    intro s hs
    exact h01 ⟨by simp; linarith [hs.2], by simp; linarith [hs.1]⟩
  obtain ⟨c, hc1, hcW, hcm⟩ := maxR _ hneg hbd h01'
  refine ⟨1 - c, b, by linarith, hb1, ?_, ?_⟩
  · intro s hs
    by_cases h0 : 0 ≤ s
    · exact hbW ⟨h0, hs.2⟩
    · have : 1 - s ∈ Icc (0 : ℝ) c := ⟨by linarith, by linarith [hs.1]⟩
      have h3 := hcW this
      simpa using h3
  · intro a' b' ha' hb1' hW
    refine ⟨?_, hbm b' (fun s hs => hW ⟨by linarith [hs.1], hs.2⟩)⟩
    have : 1 - a' ≤ c := hcm (1 - a') (fun s hs => by
      show 1 - s ∈ W
      exact hW ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    linarith

/-- If `X ≠ Y` lie on the line `PQ` and `[X,Y] ⊆ [X',Y']`, then `X'` and `Y'` lie on the line. -/
theorem ends_on_line {P Q X Y X' Y' : Plane} (hXY : X ≠ Y) (hX : ∃ x, X = lp P Q x) (hY : ∃ y, Y = lp P Q y)
    (hs : segment ℝ X Y ⊆ segment ℝ X' Y') : (∃ a, X' = lp P Q a) ∧ ∃ b, Y' = lp P Q b := by
  obtain ⟨x, rfl⟩ := hX
  obtain ⟨y, rfl⟩ := hY
  obtain ⟨a1, b1, ha1, hb1, hab1, h1⟩ := hs (left_mem_segment ℝ _ _)
  obtain ⟨a2, b2, ha2, hb2, hab2, h2⟩ := hs (right_mem_segment ℝ _ _)
  obtain rfl : a1 = 1 - b1 := by linarith
  obtain rfl : a2 = 1 - b2 := by linarith
  have hne : b2 - b1 ≠ 0 := by
    intro h0
    have : b2 = b1 := by linarith
    subst this
    exact hXY (by rw [← h1, ← h2])
  have hw : (b2 - b1) • (Y' - X') = (y - x) • (Q - P) := by
    rw [← lp_sub P Q y x, ← h2, ← h1]; module
  have hk : Y' - X' = ((y - x) / (b2 - b1)) • (Q - P) := by
    have := congrArg (fun z => (b2 - b1)⁻¹ • z) hw
    simp only [smul_smul, inv_mul_cancel₀ hne, one_smul] at this
    rw [this, div_eq_inv_mul]
  have hX' : X' = lp P Q (x - b1 * ((y - x) / (b2 - b1))) := by
    have e1 : lp P Q x = X' + b1 • (Y' - X') := by rw [← h1]; module
    have : X' = lp P Q x - b1 • (Y' - X') := by rw [e1]; abel
    rw [this, hk]; unfold lp; module
  refine ⟨⟨_, hX'⟩, x - b1 * ((y - x) / (b2 - b1)) + (y - x) / (b2 - b1), ?_⟩
  have : Y' = X' + (Y' - X') := by abel
  rw [this, hk, hX']; unfold lp; module

end Erdos634.Draft.BeesonRF23

#print axioms Erdos634.Draft.BeesonRF23.maxInterval
#print axioms Erdos634.Draft.BeesonRF23.ends_on_line
#print axioms Erdos634.Draft.BeesonRF23.seg_lp
