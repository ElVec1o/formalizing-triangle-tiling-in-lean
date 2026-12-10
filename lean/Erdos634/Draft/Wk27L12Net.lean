import Mathlib
import Erdos634.Draft.Wk27L12Chain

/-!
# Wk27L12Net: the analytic step `NetZero` of the chain identity of Laczkovich (Combinatorica 10 (1990), Lemma 12) (2026-11-22)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Combinatorica 10 (1990), Section 2, Lemma 12), Beeson-Zhang.

`netZero U : NetZero U` (see `Wk27L12Chain`): for a chain `E` of unit segments (no point of `U` strictly inside) with endpoints in `U` and satisfying `FRel` (`sum s * th w a b = 0` at generic `w`), the
weighted count of the segments with endpoint pair `{a, b}` is zero.  Proof: take `w0` in the open segment `(a, b)` on no other line through two points of `U` (`choose_s0`), displace it by `+-t` along the normal; the
sample points are generic for small `t != 0` (`eventually_gen`); the angle `th` of the edges that do not cover `w0` is continuous at `w0` (`th_cont`; a unit segment containing `w0` has the endpoints `{a, b}`: `same_of_mem_segment`),
while the angle of the edges `a b` jumps by `+-pi` (`th_wP_eq`, `rr_arg_pos`, `rr_arg_neg` of `Wk` WN3); subtracting the two limits gives `2 pi * (weighted count) = 0`.
-/

namespace Erdos634.Draft.Wk27L12Net

open scoped Classical
open Filter Topology
open Erdos634.Geometry Erdos634.CertCoord
open Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E
open Erdos634.Draft.Wk27L12Core Erdos634.Draft.Wk27L12Chain
local notation "tC" => Erdos634.Draft.LaczFormal.WN.toC
local notation "lpt" => Erdos634.Draft.Wk27L12Chain.lp

/-! ## choosing the point `w0` -/

theorem oriP_lp (x y a b : Plane) (s : ℝ) : oriP x y (lpt a b s) = (1 - s) * oriP x y a + s * oriP x y b := by
  unfold oriP Erdos634.Draft.Wk27L12Chain.lp
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

theorem choose_s0 (U : Finset Plane) (a b : Plane) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∀ x ∈ U, ∀ y ∈ U, oriP x y (lpt a b s) = 0 → oriP x y a = 0 ∧ oriP x y b = 0 := by
  set bad : Finset ℝ := (U ×ˢ U).image (fun p => oriP p.1 p.2 a / (oriP p.1 p.2 a - oriP p.1 p.2 b)) with hbad
  obtain ⟨s, hs, hsb⟩ := (Set.Ioo_infinite (zero_lt_one : (0 : ℝ) < 1)).exists_notMem_finset bad
  refine ⟨s, hs.1, hs.2, fun x hx y hy h => ?_⟩
  rw [oriP_lp] at h
  by_contra hcon
  have hAB : oriP x y a ≠ oriP x y b := by
    intro hEq
    apply hcon
    rw [← hEq] at h
    have h0 : oriP x y a = 0 := by linarith
    exact ⟨h0, by rw [← hEq]; exact h0⟩
  apply hsb
  rw [hbad, Finset.mem_image]
  refine ⟨(x, y), Finset.mem_product.2 ⟨hx, hy⟩, ?_⟩
  simp only
  have hne : oriP x y a - oriP x y b ≠ 0 := sub_ne_zero.mpr hAB
  rw [div_eq_iff hne]
  linarith

theorem exists_lp {x y p : Plane} (hxy : x ≠ y) (h : oriP x y p = 0) : ∃ α : ℝ, p = lpt x y α := by
  have hN : 0 < (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 := by
    rcases (add_nonneg (sq_nonneg (y 0 - x 0)) (sq_nonneg (y 1 - x 1))).lt_or_eq with h' | h'
    · exact h'
    · exfalso
      apply hxy
      have e0 : y 0 - x 0 = 0 := by nlinarith [sq_nonneg (y 0 - x 0), sq_nonneg (y 1 - x 1)]
      have e1 : y 1 - x 1 = 0 := by nlinarith [sq_nonneg (y 0 - x 0), sq_nonneg (y 1 - x 1)]
      ext i
      fin_cases i
      · simp; linarith
      · simp; linarith
  unfold oriP at h
  have e0 : (p 0 - x 0) * ((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2)
      = ((p 0 - x 0) * (y 0 - x 0) + (p 1 - x 1) * (y 1 - x 1)) * (y 0 - x 0) := by
    linear_combination (-(y 1 - x 1)) * h
  have e1 : (p 1 - x 1) * ((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2)
      = ((p 0 - x 0) * (y 0 - x 0) + (p 1 - x 1) * (y 1 - x 1)) * (y 1 - x 1) := by
    linear_combination (y 0 - x 0) * h
  refine ⟨((p 0 - x 0) * (y 0 - x 0) + (p 1 - x 1) * (y 1 - x 1)) / ((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2), ?_⟩
  ext i
  fin_cases i
  · show p 0 = x 0 + (((p 0 - x 0) * (y 0 - x 0) + (p 1 - x 1) * (y 1 - x 1)) / ((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2)) * (y 0 - x 0)
    have : (((p 0 - x 0) * (y 0 - x 0) + (p 1 - x 1) * (y 1 - x 1)) / ((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2)) * (y 0 - x 0) = p 0 - x 0 := by
      rw [div_mul_eq_mul_div, div_eq_iff hN.ne']
      linear_combination (-1 : ℝ) * e0
    linarith
  · show p 1 = x 1 + (((p 0 - x 0) * (y 0 - x 0) + (p 1 - x 1) * (y 1 - x 1)) / ((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2)) * (y 1 - x 1)
    have : (((p 0 - x 0) * (y 0 - x 0) + (p 1 - x 1) * (y 1 - x 1)) / ((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2)) * (y 1 - x 1) = p 1 - x 1 := by
      rw [div_mul_eq_mul_div, div_eq_iff hN.ne']
      linear_combination (-1 : ℝ) * e1
    linarith

/-! ## unit segments -/

theorem mu_zero_iff {U : Finset Plane} {a b : Plane} (h : mu U a b = 0) : ∀ z ∈ U, ¬ (z ≠ a ∧ z ≠ b ∧ z ∈ openSegment ℝ a b) := by
  unfold mu at h
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
  exact h

theorem strict_inside {U : Finset Plane} {x y : Plane} {p q t : ℝ} (hxy : x ≠ y) (ht : lpt x y t ∈ U)
    (hpt : (p < t ∧ t < q) ∨ (q < t ∧ t < p)) (hmu : mu U (lpt x y p) (lpt x y q) = 0) : False := by
  have hpq : p ≠ q := by
    rcases hpt with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> intro h <;> linarith
  have hmem : lpt x y t ∈ openSegment ℝ (lpt x y p) (lpt x y q) := by
    have hr : (t - p) / (q - p) * (q - p) = t - p := by
      rw [div_mul_cancel₀]; exact sub_ne_zero.mpr (Ne.symm hpq)
    have h0 : 0 < (t - p) / (q - p) ∧ (t - p) / (q - p) < 1 := by
      rcases hpt with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨div_pos (by linarith) (by linarith), ?_⟩
        rw [div_lt_one (by linarith)]; linarith
      · refine ⟨div_pos_of_neg_of_neg (by linarith) (by linarith), ?_⟩
        rw [div_lt_one_of_neg (by linarith)]; linarith
    have := lp_mem_openSeg (a := x) (b := y) (p := p) (q := q) h0.1 h0.2
    have e : p + (t - p) / (q - p) * (q - p) = t := by rw [hr]; ring
    rw [e] at this
    exact this
  refine mu_zero_iff hmu _ ht ⟨?_, ?_, hmem⟩
  · intro h
    have := lp_inj hxy h
    rcases hpt with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  · intro h
    have := lp_inj hxy h
    rcases hpt with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith

theorem same_of_mem_segment (U : Finset Plane) {x y : Plane} {α β s : ℝ} (hxy : x ≠ y) (hx : x ∈ U) (hy : y ∈ U)
    (ha : lpt x y α ∈ U) (hb : lpt x y β ∈ U) (hαβ : α ≠ β) (hmuab : mu U (lpt x y α) (lpt x y β) = 0) (hmuxy : mu U x y = 0)
    (hs0 : 0 < s) (hs1 : s < 1) (hw : lpt (lpt x y α) (lpt x y β) s ∈ segment ℝ x y) :
    (α = 0 ∧ β = 1) ∨ (α = 1 ∧ β = 0) := by
  have e : lpt (lpt x y α) (lpt x y β) s = lpt x y (α + s * (β - α)) := by unfold Erdos634.Draft.Wk27L12Chain.lp; module
  rw [e, segment_eq_image'] at hw
  obtain ⟨ω, ⟨hω0, hω1⟩, hωeq⟩ := hw
  have hωe : ω = α + s * (β - α) := lp_inj hxy hωeq
  have hmuxy' : mu U (lpt x y 0) (lpt x y 1) = 0 := by rw [lp_zero, lp_one]; exact hmuxy
  have hx0 : lpt x y 0 ∈ U := by rw [lp_zero]; exact hx
  have hy1 : lpt x y 1 ∈ U := by rw [lp_one]; exact hy
  have nα : ¬ (0 < α ∧ α < 1) := fun h => strict_inside hxy ha (Or.inl h) hmuxy'
  have nβ : ¬ (0 < β ∧ β < 1) := fun h => strict_inside hxy hb (Or.inl h) hmuxy'
  rcases lt_or_gt_of_ne hαβ with hlt | hgt
  · -- α < β
    have hαω : α < ω := by rw [hωe]; nlinarith
    have hωβ : ω < β := by rw [hωe]; nlinarith
    have hα0 : α ≤ 0 := by
      by_contra h
      push Not at h
      exact nα ⟨h, by linarith⟩
    have hβ1 : 1 ≤ β := by
      by_contra h
      push Not at h
      exact nβ ⟨by linarith, h⟩
    have hα0' : α = 0 := by
      by_contra h
      have hneg : α < 0 := lt_of_le_of_ne hα0 h
      exact strict_inside hxy hx0 (Or.inl ⟨hneg, by linarith⟩) hmuab
    have hβ1' : β = 1 := by
      by_contra h
      have hbig : 1 < β := lt_of_le_of_ne hβ1 (Ne.symm h)
      exact strict_inside hxy hy1 (Or.inl ⟨by linarith, hbig⟩) hmuab
    exact Or.inl ⟨hα0', hβ1'⟩
  · -- β < α
    have hβω : β < ω := by rw [hωe]; nlinarith
    have hωα : ω < α := by rw [hωe]; nlinarith
    have hβ0 : β ≤ 0 := by
      by_contra h
      push Not at h
      exact nβ ⟨h, by linarith⟩
    have hα1 : 1 ≤ α := by
      by_contra h
      push Not at h
      exact nα ⟨by linarith, h⟩
    have hβ0' : β = 0 := by
      by_contra h
      have hneg : β < 0 := lt_of_le_of_ne hβ0 h
      exact strict_inside hxy hx0 (Or.inr ⟨hneg, by linarith⟩) hmuab
    have hα1' : α = 1 := by
      by_contra h
      have hbig : 1 < α := lt_of_le_of_ne hα1 (Ne.symm h)
      exact strict_inside hxy hy1 (Or.inr ⟨by linarith, hbig⟩) hmuab
    exact Or.inr ⟨hα1', hβ0'⟩

/-! ## the sample points -/

noncomputable def nrm (a b : Plane) : Plane := mkPt (-(b 1 - a 1)) (b 0 - a 0)

noncomputable def wP (a b : Plane) (s t : ℝ) : Plane := lpt a b s + t • nrm a b

theorem wP_zero (a b : Plane) (s : ℝ) : wP a b s 0 = lpt a b s := by simp [wP]

theorem continuous_wP (a b : Plane) (s : ℝ) : Continuous (fun t : ℝ => wP a b s t) :=
  continuous_const.add (continuous_id.smul continuous_const)

theorem tC_wP (a b : Plane) (s t : ℝ) : tC (wP a b s t) = Erdos634.Draft.LaczFormal.WN.sidePt (tC a) (tC b) s t := by
  apply Complex.ext
  · rw [Erdos634.Draft.LaczFormal4E.toC_re]
    simp [wP, Erdos634.Draft.Wk27L12Chain.lp, nrm, Erdos634.Draft.LaczFormal.WN.sidePt, Erdos634.Draft.LaczFormal4E.toC_re,
      Erdos634.Draft.LaczFormal4E.toC_im]
    ring
  · rw [Erdos634.Draft.LaczFormal4E.toC_im]
    simp [wP, Erdos634.Draft.Wk27L12Chain.lp, nrm, Erdos634.Draft.LaczFormal.WN.sidePt, Erdos634.Draft.LaczFormal4E.toC_re,
      Erdos634.Draft.LaczFormal4E.toC_im]
    try ring

theorem th_cont (x y w0 : Plane) (h : w0 ∉ segment ℝ x y) : ContinuousAt (fun w : Plane => th w x y) w0 := by
  have hz : tC w0 ∉ segment ℝ ((![tC x, tC y] : Fin 2 → ℂ) 0) ((![tC x, tC y] : Fin 2 → ℂ) (0 + 1)) := by
    have e : ((0 : Fin 2) + 1) = 1 := by decide
    rw [e]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    intro hm
    exact h ((Erdos634.Draft.LaczFormal.WN.mem_segment_toC x y w0).2 hm)
  have hc := (Erdos634.Draft.LaczFormal.WN.angStep_continuousAt ![tC x, tC y] (tC w0) 0 hz).comp
    (Erdos634.Draft.LaczFormal.WN.toC.continuous.continuousAt (x := w0))
  have e : (fun w : Plane => th w x y) = (fun w => Erdos634.Draft.LaczFormal.WN.angStep ![tC x, tC y] (tC w) 0) := by
    funext w
    simp [th, Erdos634.Draft.LaczFormal.WN.angStep]
  rw [e]
  exact hc

theorem th_wP_eq (a b : Plane) (hab : a ≠ b) (s t : ℝ) : th (wP a b s t) a b = Complex.arg (Erdos634.Draft.LaczFormal.WN.rr s t) := by
  unfold th
  rw [tC_wP]
  have hd : tC b - tC a ≠ 0 := sub_ne_zero.mpr (fun h => hab (Erdos634.Draft.LaczFormal.WN.toC.injective h).symm)
  rw [Erdos634.Draft.LaczFormal.WN.ratio_sidePt hd]

theorem jump_pos (a b : Plane) (hab : a ≠ b) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    Tendsto (fun t : ℝ => th (wP a b s t) a b) (𝓝[>] 0) (𝓝 Real.pi) :=
  (Erdos634.Draft.LaczFormal.WN.rr_arg_pos hs0 hs1).congr (fun t => (th_wP_eq a b hab s t).symm)

theorem jump_neg (a b : Plane) (hab : a ≠ b) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    Tendsto (fun t : ℝ => th (wP a b s (-t)) a b) (𝓝[>] 0) (𝓝 (-Real.pi)) :=
  (Erdos634.Draft.LaczFormal.WN.rr_arg_neg hs0 hs1).congr (fun t => (th_wP_eq a b hab s (-t)).symm)

theorem sqN_pos {x y : Plane} (hxy : x ≠ y) : 0 < (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 := by
  rcases (add_nonneg (sq_nonneg (y 0 - x 0)) (sq_nonneg (y 1 - x 1))).lt_or_eq with h' | h'
  · exact h'
  · exfalso
    apply hxy
    have e0 : y 0 - x 0 = 0 := by nlinarith [sq_nonneg (y 0 - x 0), sq_nonneg (y 1 - x 1)]
    have e1 : y 1 - x 1 = 0 := by nlinarith [sq_nonneg (y 0 - x 0), sq_nonneg (y 1 - x 1)]
    ext i
    fin_cases i
    · simp; linarith
    · simp; linarith

theorem eventually_gen (U : Finset Plane) {a b : Plane} {s : ℝ} (hab : a ≠ b)
    (hw0U : lpt a b s ∉ U)
    (hcol : ∀ x ∈ U, ∀ y ∈ U, oriP x y (lpt a b s) = 0 → oriP x y a = 0 ∧ oriP x y b = 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), GenP U (wP a b s t) := by
  refine (Filter.eventually_all_finset U).2 (fun x hx => (Filter.eventually_all_finset U).2 (fun y hy => ?_))
  by_cases hxy : x = y
  · subst hxy
    have hne : lpt a b s ≠ x := fun h => hw0U (h ▸ hx)
    have hc : ContinuousAt (fun t : ℝ => wP a b s t) 0 := (continuous_wP a b s).continuousAt
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), wP a b s t ≠ x := hc.eventually_ne (by rw [wP_zero]; exact hne)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hev] with t ht
    unfold Lset
    rw [if_pos rfl]
    exact ht
  · by_cases h0 : oriP x y (lpt a b s) = 0
    · obtain ⟨h1, h2⟩ := hcol x hx y hy h0
      obtain ⟨α, hα⟩ := exists_lp hxy h1
      obtain ⟨β, hβ⟩ := exists_lp hxy h2
      have hb0 : b 0 - a 0 = (β - α) * (y 0 - x 0) := by
        rw [hα, hβ]; simp [Erdos634.Draft.Wk27L12Chain.lp]; ring
      have hb1 : b 1 - a 1 = (β - α) * (y 1 - x 1) := by
        rw [hα, hβ]; simp [Erdos634.Draft.Wk27L12Chain.lp]; ring
      have key : ∀ t, oriP x y (wP a b s t) = t * ((β - α) * ((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2)) := by
        intro t
        have e : oriP x y (wP a b s t) = oriP x y (lpt a b s) + t * ((y 0 - x 0) * (b 0 - a 0) + (y 1 - x 1) * (b 1 - a 1)) := by
          unfold oriP wP nrm Erdos634.Draft.Wk27L12Chain.lp
          simp [mkPt_zero, mkPt_one]
          ring
        rw [e, h0, hb0, hb1]
        ring
      have hαβ : β - α ≠ 0 := by
        intro h
        apply hab
        rw [hα, hβ, show α = β by linarith]
      have hk : (β - α) * ((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2) ≠ 0 := mul_ne_zero hαβ (sqN_pos hxy).ne'
      filter_upwards [self_mem_nhdsWithin] with t ht
      unfold Lset
      rw [if_neg hxy]
      intro hmem
      have := key t
      simp only [Set.mem_setOf_eq] at hmem
      rw [hmem] at this
      have ht0 : t ≠ 0 := ht
      exact (mul_ne_zero ht0 hk) this.symm
    · have hc : Continuous (fun t : ℝ => oriP x y (wP a b s t)) := (continuous_oriP x y).comp (continuous_wP a b s)
      have hev : ∀ᶠ t in 𝓝 (0 : ℝ), oriP x y (wP a b s t) ≠ 0 :=
        hc.continuousAt.eventually_ne (by rw [wP_zero]; exact h0)
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds hev] with t ht
      unfold Lset
      rw [if_neg hxy]
      exact ht

theorem sum_map_ite' (P : Edge → Prop) (f : Edge → ℝ) (E : Multiset Edge) :
    (E.map (fun e => if P e then f e else 0)).sum = ((E.filter P).map f).sum := by
  induction E using Multiset.induction_on with
  | empty => simp
  | cons e E ih =>
    by_cases h : P e
    · rw [Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons_of_pos _ h, Multiset.map_cons, Multiset.sum_cons, ih, if_pos h]
    · rw [Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons_of_neg _ h, ih, if_neg h]
      ring

/-! ## the limit values and `NetZero` -/

noncomputable def Lp (a b : Plane) (s : ℝ) (e : Edge) : ℝ :=
  if Same a b e then e.2.2 * (Real.pi * sgn a e) else e.2.2 * th (lpt a b s) e.1 e.2.1

noncomputable def Lm (a b : Plane) (s : ℝ) (e : Edge) : ℝ :=
  if Same a b e then -(e.2.2 * (Real.pi * sgn a e)) else e.2.2 * th (lpt a b s) e.1 e.2.1

theorem netZero (U : Finset Plane) : NetZero U := by
  intro E a b hU hunit hF ha hb hab hmuab
  obtain ⟨s, hs0, hs1, hcol⟩ := choose_s0 U a b
  have hw0mem : lpt a b s ∈ openSegment ℝ a b := by
    have := lp_mem_openSeg (a := a) (b := b) (p := 0) (q := 1) (r := s) hs0 hs1
    rw [lp_zero, lp_one] at this
    simpa using this
  have hw0a : lpt a b s ≠ a := fun h => by
    have := lp_inj hab (h.trans (lp_zero a b).symm)
    linarith
  have hw0b : lpt a b s ≠ b := fun h => by
    have := lp_inj hab (h.trans (lp_one a b).symm)
    linarith
  have hw0U : lpt a b s ∉ U := fun h => mu_zero_iff hmuab _ h ⟨hw0a, hw0b, hw0mem⟩
  -- edges that are not `{a, b}` do not contain `w0`
  have hseg : ∀ e ∈ E, ¬ Same a b e → lpt a b s ∉ segment ℝ e.1 e.2.1 := by
    intro e he hns hmem
    obtain ⟨hxU, hyU⟩ := hU e he
    by_cases hxy : e.1 = e.2.1
    · rw [hxy, segment_same] at hmem
      exact hw0U (by rw [Set.mem_singleton_iff.mp hmem]; exact hyU)
    · have hor : oriP e.1 e.2.1 (lpt a b s) = 0 := by
        have h := segment_sub_Lset e.1 e.2.1 hmem
        unfold Lset at h
        rw [if_neg hxy] at h
        exact h
      obtain ⟨h1, h2⟩ := hcol e.1 hxU e.2.1 hyU hor
      obtain ⟨α, hα⟩ := exists_lp hxy h1
      obtain ⟨β, hβ⟩ := exists_lp hxy h2
      have hαβ : α ≠ β := fun h => hab (by rw [hα, hβ, h])
      have haU : lpt e.1 e.2.1 α ∈ U := by rw [← hα]; exact ha
      have hbU : lpt e.1 e.2.1 β ∈ U := by rw [← hβ]; exact hb
      have hmu1 : mu U (lpt e.1 e.2.1 α) (lpt e.1 e.2.1 β) = 0 := by rw [← hα, ← hβ]; exact hmuab
      have hmu2 : mu U e.1 e.2.1 = 0 := hunit e he
      have hmem' : lpt (lpt e.1 e.2.1 α) (lpt e.1 e.2.1 β) s ∈ segment ℝ e.1 e.2.1 := by rw [← hα, ← hβ]; exact hmem
      rcases same_of_mem_segment U hxy hxU hyU haU hbU hαβ hmu1 hmu2 hs0 hs1 hmem' with ⟨h0, h1'⟩ | ⟨h0, h1'⟩
      · apply hns
        left
        exact ⟨by rw [hα, h0, lp_zero], by rw [hβ, h1', lp_one]⟩
      · apply hns
        right
        exact ⟨by rw [hβ, h1', lp_zero], by rw [hα, h0, lp_one]⟩
  -- generic sample points on both sides
  have hgen := eventually_gen U hab hw0U hcol
  have hgenP : ∀ᶠ t in 𝓝[>] (0 : ℝ), GenP U (wP a b s t) :=
    hgen.filter_mono (nhdsWithin_mono _ (fun t ht => ne_of_gt ht))
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝[>] (0 : ℝ)) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (continuous_neg (G := ℝ)).tendsto 0
      rw [neg_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact neg_ne_zero.2 (ne_of_gt ht)
  have hgenN : ∀ᶠ t in 𝓝[>] (0 : ℝ), GenP U (wP a b s (-t)) := hneg.eventually hgen
  -- the limits of the edge terms
  have limP : ∀ e ∈ E, Tendsto (fun t : ℝ => e.2.2 * th (wP a b s t) e.1 e.2.1) (𝓝[>] 0) (𝓝 (Lp a b s e)) := by
    intro e he
    by_cases hS : Same a b e
    · rcases hS with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hv : Lp a b s e = e.2.2 * Real.pi := by simp [Lp, Same, h1, h2, sgn]
        rw [hv]
        have := ((jump_pos a b hab hs0 hs1).const_mul e.2.2)
        simpa [h1, h2] using this
      · have hv : Lp a b s e = e.2.2 * (-Real.pi) := by
          simp [Lp, Same, h1, h2, sgn, Ne.symm hab]
        rw [hv]
        have h3 := ((jump_pos a b hab hs0 hs1).neg.const_mul e.2.2)
        have hpt : ∀ w, GenP U w → e.2.2 * -th w a b = e.2.2 * th w e.1 e.2.1 := by
          intro w hw
          have h0 := (th_isCochain U hw).1 a ha b hb
          rw [h1, h2]
          have h' : th w b a = - th w a b := by linarith
          rw [h']
        exact h3.congr' (hgenP.mono fun t ht => hpt _ ht)
    · have hv : Lp a b s e = e.2.2 * th (lpt a b s) e.1 e.2.1 := by simp [Lp, hS]
      rw [hv]
      have hc : ContinuousAt (fun t : ℝ => th (wP a b s t) e.1 e.2.1) 0 :=
        ContinuousAt.comp (g := fun w => th w e.1 e.2.1) (by rw [wP_zero]; exact th_cont _ _ _ (hseg e he hS))
          (continuous_wP a b s).continuousAt
      have := (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).const_mul e.2.2
      simpa [wP_zero] using this
  have limM : ∀ e ∈ E, Tendsto (fun t : ℝ => e.2.2 * th (wP a b s (-t)) e.1 e.2.1) (𝓝[>] 0) (𝓝 (Lm a b s e)) := by
    intro e he
    by_cases hS : Same a b e
    · rcases hS with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hv : Lm a b s e = e.2.2 * (-Real.pi) := by simp [Lm, Same, h1, h2, sgn]
        rw [hv]
        have := ((jump_neg a b hab hs0 hs1).const_mul e.2.2)
        simpa [h1, h2] using this
      · have hv : Lm a b s e = e.2.2 * Real.pi := by
          simp [Lm, Same, h1, h2, sgn, Ne.symm hab]
        rw [hv]
        have h3 := ((jump_neg a b hab hs0 hs1).neg.const_mul e.2.2)
        have hpt : ∀ w, GenP U w → e.2.2 * -th w a b = e.2.2 * th w e.1 e.2.1 := by
          intro w hw
          have h0 := (th_isCochain U hw).1 a ha b hb
          rw [h1, h2]
          have h' : th w b a = - th w a b := by linarith
          rw [h']
        have h4 : Tendsto (fun t : ℝ => e.2.2 * -th (wP a b s (-t)) a b) (𝓝[>] 0) (𝓝 (e.2.2 * Real.pi)) := by simpa using h3
        exact h4.congr' (hgenN.mono fun t ht => hpt _ ht)
    · have hv : Lm a b s e = e.2.2 * th (lpt a b s) e.1 e.2.1 := by simp [Lm, hS]
      rw [hv]
      have hc : ContinuousAt (fun t : ℝ => th (wP a b s (-t)) e.1 e.2.1) 0 :=
        ContinuousAt.comp (g := fun w => th w e.1 e.2.1) (f := fun t : ℝ => wP a b s (-t))
          (by simp only [neg_zero, wP_zero]; exact th_cont _ _ _ (hseg e he hS))
          ((continuous_wP a b s).comp continuous_neg).continuousAt
      have := (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).const_mul e.2.2
      simpa [wP_zero] using this
  have hsumP := tendsto_multiset_sum E limP
  have hsumM := tendsto_multiset_sum E limM
  have hP0 : (E.map (Lp a b s)).sum = 0 :=
    tendsto_nhds_unique hsumP (tendsto_const_nhds.congr' (hgenP.mono fun t ht => (hF _ ht).symm))
  have hM0 : (E.map (Lm a b s)).sum = 0 :=
    tendsto_nhds_unique hsumM (tendsto_const_nhds.congr' (hgenN.mono fun t ht => (hF _ ht).symm))
  have hdiff : (E.map (Lp a b s)).sum - (E.map (Lm a b s)).sum
      = 2 * Real.pi * ((E.filter (Same a b)).map (fun e => e.2.2 * sgn a e)).sum := by
    rw [← Multiset.sum_map_sub]
    have hc : ∀ e ∈ E, Lp a b s e - Lm a b s e = if Same a b e then 2 * Real.pi * (e.2.2 * sgn a e) else 0 := by
      intro e _
      unfold Lp Lm
      split_ifs <;> ring
    rw [Multiset.map_congr rfl hc, sum_map_ite' (Same a b) (fun e => 2 * Real.pi * (e.2.2 * sgn a e)), Multiset.sum_map_mul_left]
  rw [hP0, hM0, sub_self] at hdiff
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  exact (mul_eq_zero.1 hdiff.symm).resolve_left hpi

end Erdos634.Draft.Wk27L12Net

#print axioms Erdos634.Draft.Wk27L12Net.netZero
#print axioms Erdos634.Draft.Wk27L12Net.choose_s0
#print axioms Erdos634.Draft.Wk27L12Net.exists_lp
#print axioms Erdos634.Draft.Wk27L12Net.same_of_mem_segment
#print axioms Erdos634.Draft.Wk27L12Net.eventually_gen
#print axioms Erdos634.Draft.Wk27L12Net.jump_pos
#print axioms Erdos634.Draft.Wk27L12Net.th_cont
